#include <TMB.hpp>

// Mean negative log likelihood. M is the empirical second moment of
// (1,Y0,Y1,...,Y4). Differentiating also in M recovers unit scores.
template<class Type>
Type objective_function<Type>::operator() () {
  DATA_SCALAR(ridge);
  PARAMETER_VECTOR(p);
  PARAMETER_MATRIX(M);
  Type r = tanh(p(0)), d = tanh(p(1)), u = exp(p(2)), e = exp(p(3));
  Type a = exp(p(6)), v = exp(p(7)), av = tanh(p(8))*sqrt(a*v);
  vector<Type> b(4);
  b << 0,0,1,d;
  matrix<Type> R(4,6), V(4,4), L(4,4);
  R.setZero();
  L.setZero();
  // Propagate means down the rows, covariance down the rows and across columns.
  for (int i=0; i<4; ++i) {
    R(i,0) = -p(4)-b(i)*p(5);
    R(i,1) = i==0 ? -r : r*R(i-1,1);
    if(i>0) R(i,0) += r*R(i-1,0);
    R(i,i+2) = 1;
    for (int j=0; j<4; ++j) {
      V(i,j) = a + b(i)*b(j)*v + (b(i)+b(j))*av;
      if(i==j) V(i,j) += u;
      if(i==3 && j==3) V(i,j) += e;
      if(i>0) V(i,j) += r*V(i-1,j);
    }
  }
  for (int j=1; j<4; ++j)
    for (int i=0; i<4; ++i) V(i,j) += r*V(i,j-1);
  // L L' = V + ridge I. Overwrite R by L^{-1} R.
  Type loss = 0;
  for (int i=0; i<4; ++i) {
    V(i,i) += ridge;
    for (int j=0; j<=i; ++j) {
      Type x = V(i,j);
      for (int k=0; k<j; ++k) x -= L(i,k)*L(j,k);
      if (i==j) L(i,j) = sqrt(x);
      else L(i,j) = x/L(j,j);
    }
    loss += (log(L(i,i)) + Type(0.5)*log(Type(2*M_PI)))*M(0,0);
    for (int j=0; j<6; ++j) {
      for (int k=0; k<i; ++k) R(i,j) -= L(i,k)*R(k,j);
      R(i,j) /= L(i,i);
    }
    for (int j=0; j<6; ++j)
      for (int k=0; k<6; ++k) loss += Type(0.5)*R(i,j)*R(i,k)*M(j,k);
  }
  return loss;
}
