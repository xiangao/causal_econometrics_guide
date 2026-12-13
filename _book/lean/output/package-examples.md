We replay the seven R examples in `package-ecosystem.qmd` at R book
commit `9068c14`. We use the installed packages and skip installation
commands. The [replay code](../code/package_examples.R) reads the
original blocks.

``` r
source("../code/package_examples.R")
z <- suppressPackageStartupMessages(package_examples())
```

## Graph inputs

For the observed common-cause graph, `dagitty` returned the single
adjustment set containing X. The `ggdag` plot built with 4 layers.

The front-door example has two directed edges, $A\to M$ and $M\to Y$,
and two reciprocal rows for $A\leftrightarrow Y$. We hold the vertices
fixed and change only the order of the edge table. We check that igraph
retained that order, that the code tagged both confounding rows, and
that `causal.effect` produced the expected formula.

``` r
c(endpoint_rule = z$edges, positions_2_and_4 = z$fixed)
```

    ##     endpoint_rule positions_2_and_4
    ##                24                 4

Matching the endpoints gave the same expression in all 24 orders. The
two confounding rows occupied positions 2 and 4 in only four orders. The
output is

$$
\sum_m P(m\mid a)\sum_{a'}P(y\mid a',m)P(a').
$$

Theorem `appendixExpression` in
[PackageExample.lean](../CausalEconometricsLean/PackageExample.lean)
verifies the result in the Lean identification algorithm. The two
directed edges and the confounding pair have distinct endpoints in this
graph. In a bow graph the direct and confounding copies of $A\to Y$ have
identical endpoints. They require separate labels.

## Regression and discovery templates

For `fixest` we generate a balanced panel of 100 units and six periods.
Independent standard normals give the regressor and instrument. The
endogenous regressor adds independent standard normal noise to the
instrument. Conditional on the regressors, the outcome is Poisson with
mean $\mathrm{pop}\exp(0.3x + 0.2x_{\mathrm{endo}})$, where the exposure
is uniform on integers 50 through 100. All 3 regression examples
returned finite estimates. The `etwfe` example on `did::mpdta` returned
4 event times.

For discovery we draw 2,000 independent copies of $Y=X+Z+E$ with three
independent standard normal inputs. These calls check that the templates
accept the supplied data.

``` r
z$algorithms
```

    ##    pc_fit   ges_fit   fci_fit  rfci_fit
    ##  "pcAlgo"    "list" "fciAlgo" "fciAlgo"

## Mediation

We use Chapter 20's seed and 10,000 observations. The treatment and both
noise terms are independent standard normals. The mediator is $0.5X+E_M$
and the outcome is $0.7M+0.3X+E_Y$. The appendix uses $c$ for the direct
path. We checked that the estimated total equals the regression slope of
outcome on treatment to within $10^{-7}$.

``` r
z$paths
```

    ##         c  indirect     total
    ## 0.2855822 0.3571598 0.6427419

``` r
pkgs <- c("dagitty","ggdag","igraph","causaleffect","fixest","etwfe","did","pcalg","lavaan")
print(vapply(pkgs, function(x) as.character(packageVersion(x)), character(1)))
```

    ##      dagitty        ggdag       igraph causaleffect       fixest        etwfe
    ##      "0.3.4"     "0.2.13"      "2.3.3"     "1.3.15"     "0.14.2"      "0.6.2"
    ##          did        pcalg       lavaan
    ##      "2.5.1"     "2.7.12"      "0.7.2"
