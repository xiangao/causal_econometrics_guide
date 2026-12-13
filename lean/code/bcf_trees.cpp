#include <Rcpp.h>
#include <fstream>
#include <vector>
#include <map>
#include <cmath>
using namespace Rcpp;

namespace {
struct Node {
  int variable, left=-1, right=-1, slot=-1;
  double cut=0;
};
struct Draw {
  std::vector<std::vector<Node>> trees;
  std::vector<double> leaves;
  std::vector<int> splits;
};
using Forest = std::vector<Draw>;

template<typename T>
T take(std::istream& input) {
  T x;
  if (!(input >> x)) stop("Malformed tree file");
  return x;
}
}

// [[Rcpp::export]]
SEXP readBCF(std::string path, int predictors, int count, int draws) {
  std::ifstream in(path);
  if (take<int>(in)!=predictors) stop("Unexpected cutpoint header");
  std::vector<std::vector<double>> cuts(predictors);
  for (auto& row : cuts) {
    int m=take<int>(in);
    if (m<1 || m>10000) stop("Unexpected number of cutpoints");
    for (int j=0;j<m;++j) row.push_back(take<double>(in));
  }
  if (take<int>(in)!=count || take<int>(in)!=predictors || take<int>(in)!=draws)
    stop("Unexpected forest dimensions");
  XPtr<Forest> ptr(new Forest(draws),true);
  for (auto& draw : *ptr) {
    draw.splits.assign(predictors,0);
    for (int k=0;k<count;++k) {
      int m=take<int>(in);
      if (m<1 || m>4000 || m%2==0) stop("Invalid tree size");
      std::vector<Node> tree(m);
      std::map<int,int> ix;
      std::vector<int> rule(m);
      std::vector<double> value(m);
      for (int j=0;j<m;++j) {
        int id=take<int>(in);
        if (id<1 || id>1000000000 || !ix.emplace(id,j).second) stop("Invalid node ID");
        tree[j].variable=take<int>(in);
        rule[j]=take<int>(in);
        value[j]=take<double>(in);
      }
      if (ix.at(1)!=0) stop("Root not first");
      for (const auto &item : ix) {
        int id=item.first, j=item.second;
        if (id>1 && !ix.count(id/2)) stop("Missing parent");
        Node &a=tree[j];
        if (ix.count(2*id)!=ix.count(2*id+1)) stop("One child");
        if (ix.count(2*id)) {
          a.left=ix.at(2*id);
          a.right=ix.at(2*id+1);
          a.cut=cuts.at(a.variable).at(rule[j]);
          ++draw.splits.at(a.variable);
        } else {
          a.slot=draw.leaves.size();
          draw.leaves.push_back(value[j]);
        }
      }
      draw.trees.push_back(std::move(tree));
    }
  }
  std::string extra;
  if (in >> extra) stop("Unconsumed tree data");
  return ptr;
}

// [[Rcpp::export]]
List bcfBasis(SEXP object, int iter, NumericMatrix x) {
  XPtr<Forest> ptr(object);
  const Draw &d=ptr->at(iter-1);
  if (x.ncol()!=(int)d.splits.size()) stop("Wrong design");
  NumericMatrix basis(x.nrow(),d.leaves.size());
  for (auto const& tree : d.trees) {
    for (int i=0;i<x.nrow();++i) {
      const Node *a=&tree[0];
      while (a->slot<0) a=&tree[x(i,a->variable)<a->cut ? a->left : a->right];
      basis(i,a->slot)=1;
    }
  }
  return List::create(_["X"]=basis,_["leaf"]=d.leaves,_["splits"]=d.splits);
}
