We replicate `rdd8` after Equation 11 in `iv-rdd.qmd` at R book commit
`9068c14`. We reuse the data selection in `rdd5`, rerun `rdd8` and check
the returned test results against the book cache. We ask which
probabilities follow from complete random assignment of the side labels
within the two adjacent quarters. We also allow unequal assignment odds
as a sensitivity analysis.

### What is the comparison?

We have 2285 observations at $-0.5$ quarters and 2214 at $+0.5$. We
subtract the left mean from the right. For each fixed binary response we
write $N$ for the total, $n$ for the right count, $K$ for all successes
and $k$ for successes on the right. Given $n$, complete random
assignment makes all subsets of size $n$ equally likely. Under a sharp
null the response stays fixed across assignments.

$$
D(k)=\frac{Nk-nK}{n(N-n)},\qquad
P(k=j)=\frac{\binom Kj\binom{N-K}{n-j}}{\binom Nn}.
$$

We sum integer weights over all $j$ with $|Nj-nK|\ge|Nk-nK|$. We use
arbitrary-precision integers and convert the final probability to a
double. We verify that the weights sum to the denominator and compare
each probability with `dhyper`. L and R below are counts of ones.

    ##            L   R         diff         exact
    ## veteran 1097 924 -0.062743354 2.3730285e-05
    ## owner    694 596 -0.034523887 1.1114320e-02

### How close are the 999 shuffles?

The package resets the seed to 1 for each test. We regenerate the same
label vectors and count extreme draws with integer comparisons. The raw
estimate divides this count by 999. The last column includes the
observed assignment and divides by 1,000. With $p$ the exact conditional
probability, the chance of no hits in independent draws is
$(1-p)^{999}$.

    ##               no_hits count         raw  plus
    ## veteran 9.7657196e-01     0 0.000000000 0.001
    ## owner   1.4156043e-05    11 0.011011011 0.012

At the 5% level both Monte Carlo conventions reject for at most 49 hits.
To compute rejection probabilities under the sharp null, we average over
possible observed counts $j$ with their hypergeometric probabilities.
For each $j$ the number of simulated hits has the binomial law with 999
trials and the corresponding exact tail probability. The final column
gives the unconditional probability that the raw fraction equals zero.
It differs from the chance of no hits conditional on the observed counts
above.

    ##          exact_size     mc_size      raw_zero
    ## veteran 0.047868025 0.048283956 0.00095002482
    ## owner   0.047926817 0.048116649 0.00094523584

### Which probability belongs to the IV estimate?

The Wald estimate divides the ownership difference by the veteran
difference. We center ownership minus the slope times veteran status
within each side. With residuals $u_i$ and first stage $D_W$ the HC1
variance is

$$
\frac{N}{N-2}\frac{1}{D_W^2}
\left(\frac{\sum_{i\in R}u_i^2}{n^2}+
\frac{\sum_{i\in L}u_i^2}{(N-n)^2}\right).
$$

We reproduce the package's large-sample normal test. Its randomization
p-value field is missing. An exact test of a proposed $t$ by permuting
the adjusted outcomes requires $Y_i(a)-tW_i(a)$ to be unchanged over
assignments $a$. A restriction on the average effect alone does not
impose that equality.

    ##       ratio          se           p
    ## 0.550239747 0.242450891 0.023238576

### Are the counts balanced?

Why do we get the same answer twice when we widen the window? In each
successive pair of radii we haven’t added anybody. We get back the
two-sided tests of equal counts with a binomial and a probability of one
half. We used the package’s jackknife statistic to check the robust
density p-value too. The package tells us we have ties and adjusts the
estimates and standard errors. We haven’t shown we can use the
continuous density reference distribution with these discrete scores.

    ##       radius  left right           p
    ##  [1,]    0.5  2285  2214 0.296663055
    ##  [2,]    1.0  2285  2214 0.296663055
    ##  [3,]    1.5  4605  4493 0.244534326
    ##  [4,]    2.0  4605  4493 0.244534326
    ##  [5,]    2.5  6911  6756 0.187736684
    ##  [6,]    3.0  6911  6756 0.187736684
    ##  [7,]    3.5  9361  9310 0.714425785
    ##  [8,]    4.0  9361  9310 0.714425785
    ##  [9,]    4.5 11934 11641 0.057199497
    ## [10,]    5.0 11934 11641 0.057199497

    ## [1] 0.60676289

Ask us to put four people on the right and four on the left. Now let us
choose who goes on the right on the basis of a characteristic you can’t
see. Let that same characteristic determine both potential outcomes and
give everybody an effect of zero. Try all the ways we could have made
the choice. Each time only the four we picked and the other four give an
absolute difference as big as the one we observed. We have perfect
balance in the counts.

### How sensitive is each lower tail?

We condition independent side assignments on $n$ and allow the ratio of
any two right-side odds to be at most $\Gamma$. A sharp upper bound on
$P(k\le k_{\rm obs})$ weights count $j$ by
$\binom Kj\binom{N-K}{n-j}\Gamma^{n-j}$. The bound is attained by giving
failures $\Gamma$ times the odds of successes. We check the formula for
eight people, four successes and $k\le1$, with $\Gamma=1.2$, over all
256 endpoint odds vectors.

    ##      balanced      selected largest_lower       formula
    ##   1.000000000   0.028571429   0.292070879   0.292070879

We evaluate each mortgage response separately. To allow either direction
we allocate 2.5% to each tail. The threshold gives the odds ratio where
the worst lower tail reaches 2.5%. These lower tails differ from the
absolute-difference p-values above. The data do not estimate $\Gamma$.

    ##                 veteran        owner
    ## G1        1.3258667e-05 0.0057382321
    ## G1.02     5.4143521e-05 0.0129541568
    ## G1.05     3.5221467e-04 0.0368786031
    ## G1.1      4.4974058e-03 0.1393932107
    ## G1.15     3.0648432e-02 0.3410420360
    ## G1.2      1.2257290e-01 0.5928239212
    ## threshold 1.1439012e+00 1.0381645750

    ## causaldata  rdlocrand  rddensity        gmp
    ##    "0.1.4"      "3.0"      "3.0"  "0.7.5.1"
