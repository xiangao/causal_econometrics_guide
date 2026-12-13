#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
quarto pandoc README.md --from=markdown --standalone --toc \
  --metadata pagetitle='Causal Econometrics with R in Lean' \
  --include-in-header=<(echo '<script>window.MathJax = {tex: {processEscapes: true}}</script>') \
  --mathjax=https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js \
  -o CausalEconometrics.html
