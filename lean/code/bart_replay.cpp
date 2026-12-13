// Independent replay of the Chapter 11 wbart trace, using retained states only.
// [[Rcpp::plugins(openmp)]]
// [[Rcpp::plugins(cpp17)]]
#include <Rcpp.h>
#include <algorithm>
#include <cmath>
#include <map>
#include <sstream>
#include <vector>

namespace {
struct Node {
  int id, feature, cut, left = -1, right = -1;
  double value, threshold = 0;
  bool terminal() const { return left < 0; }
};
struct Tree {
  std::vector<Node> nodes;
  std::map<int,int> index;
  int leaves = 0, cherries = 0;
  bool usesD = false;

  int route(const double* x, int n, int i, int d) const {
    int a = 0;
    while (!nodes[a].terminal()) {
      const auto& h = nodes[a];
      const double v = h.feature == 0 ? d : x[i+n*h.feature];
      a = v < h.threshold ? h.left : h.right;
    }
    return a;
  }

  // The proposal counts assume at least one unused cut at every leaf.
  // Track allowable cut indices along each root-to-leaf path.
  void bounds(int a, std::vector<int> lo, std::vector<int> hi) const {
    const Node& h = nodes[a];
    if (h.terminal()) {
      for (size_t j=0; j<lo.size(); ++j) if (lo[j] <= hi[j]) return;
      Rcpp::stop("Exhausted leaf invalidates proposal count");
    }
    int k = h.feature;
    if (h.cut < lo[k] || h.cut > hi[k]) Rcpp::stop("Repeated or out-of-range split");
    auto lhi = hi;
    lhi[k] = h.cut-1;
    auto rlo = lo;
    rlo[k] = h.cut+1;
    bounds(h.left,lo,lhi);
    bounds(h.right,rlo,hi);
  }

  Tree(std::istream& stream, const std::vector<std::vector<double>>& cuts) {
    int size;
    if (!(stream >> size) || size<1 || size>3999) Rcpp::stop("Invalid tree size");
    nodes.resize(size);
    for(int a=0; a<size; ++a) {
      Node& h = nodes[a];
      if (!(stream >> h.id >> h.feature >> h.cut >> h.value) ||
          h.id<1 || h.id>100000000 || index.count(h.id) ||
          !std::isfinite(h.value)) Rcpp::stop("Malformed tree node");
      index[h.id] = a;
    }
    if (nodes[0].id!=1) Rcpp::stop("Missing root");
    for(auto& h : nodes) {
      if (h.id!=1 && !index.count(h.id/2)) Rcpp::stop("Missing parent");
      if (index.count(h.id*2)!=index.count(h.id*2+1)) Rcpp::stop("Incomplete split");
      if (!index.count(h.id*2)) { ++leaves; continue; }
      h.left = index.at(h.id*2);
      h.right = index.at(h.id*2+1);
      if(h.feature<0 || h.feature>=int(cuts.size()) ||
         h.cut<0 || h.cut>=int(cuts[h.feature].size())) Rcpp::stop("Invalid cut");
      h.threshold = cuts[h.feature][h.cut];
      usesD |= (h.feature==0);
    }
    for(const auto& h : nodes)
      if (!h.terminal() && nodes[h.left].terminal() && nodes[h.right].terminal())
        ++cherries;
    std::vector<int> hi;
    for(const auto& v : cuts) hi.push_back(int(v.size())-1);
    bounds(0,std::vector<int>(cuts.size()),hi);
  }
};

struct Change {
  int direction = 0, parent = 0;
  Change(const Tree& old, const Tree& cur) {
    direction = cur.leaves-old.leaves;
    const Tree& a = direction>0 ? old : cur;
    const Tree& b = direction>0 ? cur : old;
    if (std::abs(direction)>1) Rcpp::stop("More than one structure move");
    for(const auto& h : a.nodes) {
      if (!b.index.count(h.id)) Rcpp::stop("Non-nested trees");
      const auto& k = b.nodes[b.index.at(h.id)];
      if (h.terminal() && !k.terminal()) {
        if (parent || !b.nodes[k.left].terminal() || !b.nodes[k.right].terminal())
          Rcpp::stop("Invalid grow/prune");
        parent = h.id;
      }
      if (!h.terminal() && (k.terminal() || h.feature!=k.feature || h.cut!=k.cut))
        Rcpp::stop("Existing split changed");
    }
    if ((direction!=0)!=(parent!=0)) Rcpp::stop("Structure mismatch");
  }
};

struct Sample {
  int n = 0, balance = 0;
  double sum = 0;
  void add(double r) { n++; sum+=r; }
};

struct Trace {
  int leaves = 0, smallest = 100000, active = 0, grow = 0, prune = 0;
  double train = 0, treated = 0, control = 0, contrast = 0;
  double minLogAccept = 0;
  std::vector<double> leafZ, ateZ, edge;
};

// Integrated normal likelihood relative to zero leaf contribution.
double logFactor(int n,double sum,double s2,double v) {
  return -.5*std::log1p(n*v/s2)+.5*sum*sum*v/(s2*(s2+n*v));
}
} // namespace

// [[Rcpp::export]]
Rcpp::List replayBART(std::string text, Rcpp::List cutpoints,
  Rcpp::NumericMatrix x, Rcpp::NumericVector y, double center,
  Rcpp::NumericVector scaleBefore, double v, Rcpp::NumericMatrix train,
  Rcpp::NumericMatrix treated, Rcpp::NumericMatrix control, int workers) {
  const int n = x.nrow();
  std::istringstream source(text);
  int S,m,p;
  if (!(source >> S >> m >> p) || S!=1000 || m!=200 || n!=2000 || p!=6 ||
      x.ncol()!=p || y.size()!=n || cutpoints.size()!=p || scaleBefore.size()!=S ||
      train.nrow()!=S || train.ncol()!=n || treated.nrow()!=S || treated.ncol()!=n ||
      control.nrow()!=S || control.ncol()!=n || workers<1 || workers>6 || !(v>0))
    Rcpp::stop("Unexpected chapter inputs");
  std::vector<std::vector<double>> cuts;
  for (int k=0;k<p;++k) cuts.push_back(Rcpp::as<std::vector<double>>(cutpoints[k]));
  std::vector<Tree> forest;
  forest.reserve(m*S);
  std::vector<Change> edges;
  for (int k=0;k<S*m;++k) {
    forest.emplace_back(source,cuts);
    if (k>=m) edges.emplace_back(forest[k-m],forest[k]);
    if (k%10000==0) Rcpp::checkUserInterrupt();
  }
  std::string extra;
  if (source>>extra) Rcpp::stop("Extra serialized records");
  const double *X=x.begin(), *Y=y.begin(), *sigma=scaleBefore.begin();
  const double *Yhat=train.begin(), *F1=treated.begin(), *F0=control.begin();
  std::vector<Trace> out(S);
  // Each sweep starts from the previous serialized forest, not a chain
  // shared across workers. No R API calls occur inside this loop.
  #pragma omp parallel for num_threads(workers) schedule(static)
  for (int s=0;s<S;++s) {
    auto& z=out[s];
    const double s2=sigma[s]*sigma[s];
    std::vector<double> f(n,center), f0(n,center), f1(n,center);
    std::vector<int> prev(n*m);
    if(s>0) for(int j=0;j<m;++j) {
      const auto& old=forest[(s-1)*m+j];
      for(int i=0;i<n;++i) {
        int a=old.route(X,n,i,int(X[i]));
        prev[j*n+i]=a;
        f[i]+=old.nodes[a].value;
      }
    }
    for(int j=0;j<m;++j) {
      const auto& cur=forest[s*m+j];
      const auto& old=forest[(s>0 ? s-1 : s)*m+j];
      const Change* move=s==0 ? nullptr : &edges[(s-1)*m+j];
      const int dir=s==0 ? 0 : move->direction;
      const auto& big=dir>0 ? cur : old;
      const auto& small=dir>0 ? old : cur;
      std::vector<Sample> stats(cur.nodes.size()), split(dir ? big.nodes.size() : 0);
      z.leaves+=cur.leaves;
      z.active+=cur.usesD;
      for(int i=0;i<n;++i) {
        int d=int(X[i]);
        int a=cur.route(X,n,i,d);
        int alt=cur.usesD ? cur.route(X,n,i,1-d) : a;
        int a1=d ? a : alt, a0=d ? alt : a;
        f0[i]+=cur.nodes[a0].value;
        f1[i]+=cur.nodes[a1].value;
        stats[a1].balance++;
        stats[a0].balance--;
        int b=prev[j*n+i];
        if(s>0) f[i]-=old.nodes[b].value;
        double r=Y[i]-f[i];
        stats[a].add(r);
        if(dir) split[dir>0 ? a : b].add(r);
        f[i]+=cur.nodes[a].value;
      }
      double value=0, mean=0, variance=0;
      for(size_t k=0;k<cur.nodes.size();++k) if(cur.nodes[k].terminal()) {
        const auto& u=stats[k];
        z.smallest=std::min(z.smallest,u.n);
        double c=double(u.balance)/n;
        double theta=cur.nodes[k].value;
        value+=c*theta;
        if(s>0) {
          double prec=1/v+u.n/s2, post=u.sum/(s2*prec);
          z.leafZ.push_back((theta-post)*std::sqrt(prec));
          mean+=c*post;
          variance+=c*c/prec;
        }
      }
      z.contrast+=value;
      if(s>0 && variance>0) z.ateZ.push_back((value-mean)/std::sqrt(variance));
      if(dir) {
        z.grow+=dir>0;
        z.prune+=dir<0;
        const auto& parent=big.nodes[big.index.at(move->parent)];
        const auto& l=split[parent.left];
        const auto& r=split[parent.right];
        int depth=0;
        for(int id=parent.id;id>1;id/=2) ++depth;
        double pg=.95/std::pow(depth+1.,2), stop=1-.95/std::pow(depth+2.,2);
        double birth=(small.leaves==1 ? 1. : .5)/small.leaves;
        double death=.5/big.cherries;
        double pr=pg*stop*stop*death/((1-pg)*birth);
        double bf=logFactor(l.n,l.sum,s2,v)+logFactor(r.n,r.sum,s2,v)
                  -logFactor(l.n+r.n,l.sum+r.sum,s2,v);
        double logr=dir*(std::log(pr)+bf);
        z.minLogAccept=std::min(z.minLogAccept,logr);
        if(z.edge.empty())
          z.edge={double(dir),double(l.n),l.sum,double(r.n),r.sum,s2,v,pr,bf};
      }
    }
    for(int i=0;i<n;++i) {
      z.train=std::max(z.train,std::abs(f[i]-Yhat[s+S*i]));
      z.treated=std::max(z.treated,std::abs(f1[i]-F1[s+S*i]));
      z.control=std::max(z.control,std::abs(f0[i]-F0[s+S*i]));
    }
  }
  Rcpp::NumericMatrix result(S,10), examples(S,9);
  std::vector<double> leaf, ate;
  for(int s=0;s<S;++s) {
    const auto& a=out[s];
    result(s,0)=a.leaves;
    result(s,1)=a.smallest;
    result(s,2)=a.active;
    result(s,3)=a.grow;
    result(s,4)=a.prune;
    result(s,5)=a.train;
    result(s,6)=a.treated;
    result(s,7)=a.control;
    result(s,8)=a.contrast;
    result(s,9)=a.minLogAccept;
    for(int j=0;j<9;++j) examples(s,j)=a.edge.empty()? NA_REAL : a.edge[j];
    leaf.insert(leaf.end(),a.leafZ.begin(),a.leafZ.end());
    ate.insert(ate.end(),a.ateZ.begin(),a.ateZ.end());
  }
  return Rcpp::List::create(Rcpp::Named("summary")=result,
    Rcpp::Named("examples")=examples,Rcpp::Named("leaf")=leaf,Rcpp::Named("ate")=ate);
}
