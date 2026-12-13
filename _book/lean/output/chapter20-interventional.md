We check equations 15 and 16 against the binary generator in
`mediation.qmd` at R book commit `9068c14`. We ask which mean the
package estimates, what its reported influence values measure and
whether the result depends on the order of the levels of Z.

## Population check

The three baseline variables W are binary. Treatment A depends on W. The
confounder Z depends on A and W, the mediator M depends on A, Z and W,
and the outcome Y depends on all four. We enumerate all 128 records with
the Bernoulli probabilities in `med7`. Six have zero probability because
the reciprocal in the outcome equation is infinite and the response is
certain.

At each W we draw Z under treatment a and independently draw M from its
marginal under treatment c. We average the response over the product
distribution and then over W. For the ordinary total effect we retain
the joint distribution within each arm.

          IDE         IIE       total         ATE
  ----------- ----------- ----------- -----------
    -0.073988   -0.024588   -0.098576   -0.083389

We differentiate the direct contrast by adding a small mass at one
record and scaling the original distribution to keep total probability
one. We compare the analytic derivative with the central difference at
steps of plus and minus 1e-8. Over all 122 positive records the largest
absolute error is 1.544e-07. The covariance matrix below uses the true
probabilities. The columns correspond to the baseline mean, the outcome
residual, the Z correction and the mediator correction.

                W          Y           Z           M
  --- ----------- ---------- ----------- -----------
  W     0.0023617   0.000000   0.0000000   0.0000000
  Y     0.0000000   3.659401   0.0000000   0.0000000
  Z     0.0000000   0.000000   0.0270460   0.0035162
  M     0.0000000   0.000000   0.0035162   0.0056558

The Z and mediator terms share control records and have nonzero
covariance. Summing the full matrix gives the variance per record. At
1,000 observations the reference standard error is 0.06084.

## Population logistic regressions

We solve the population score equations of the additive logistic
regressions for Y given M, Z, A and W, A given M and W, and Z given A, M
and W. The regressions of A on W and Z on A and W are correct by
construction. The Z correction then has mean zero. The baseline
prediction plus the mediator correction averages to the standardized
fitted response. We evaluate the outcome correction both directly and
divided by its mean weight, as in the large-fold limit. These
calculations assume convergence to the stated score roots and stable
auxiliary fits. They do not establish convergence of the software.

  -------------------------------------------------------------------------------------
                   mass        truth       plugin          raw   normalized        bias
  --------- ----------- ------------ ------------ ------------ ------------ -----------
  treated     0.9948717    0.6234494    0.6353508    0.6269757    0.6269325   0.0034832

  control     0.9985132    0.6974372    0.6904603    0.6988147    0.6988271   0.0013900

  IDE                NA   -0.0739878   -0.0551095   -0.0718390   -0.0718946   0.0020932
  -------------------------------------------------------------------------------------

Mass is the mean outcome weight. The plug-in column standardizes the
fitted outcome over the true product law. Bias is normalized minus
truth. We independently check the bias by averaging the weight error
times the outcome residual. The direct contrast combines two separate
normalized means.

## Seeded targeting diagnostics

We rerun chunks 7 through 10 with `medoutcon` 0.2.4. We check the 1,000
observed rows, both estimates, their standard errors and every returned
influence value against the book caches. The reported column is the
average of the returned influence values.

                   theta         se   reported         low       high
  ---------- ----------- ---------- ---------- ----------- ----------
  one_step     -0.070755   0.050412   0.000000   -0.169560   0.028050
  tmle         -0.067949   0.051611   0.020968   -0.169105   0.033206

    a   source   iterations    tolerance              Y   Z   M
  --- -------- ------------ ------------ -------------- --- ---
    0        0            1   0.00337123   -0.000165739   0   0
    1        0            1   0.00668730    0.000858240   0   0

  -------------------------------------------------------------------------------
        initial      targeted     reported   recomputed   initial_se   updated_se
  ------------- ------------- ------------ ------------ ------------ ------------
    -0.04698125   -0.06794933   0.02096808   0.00102398   0.05161091   0.06017065

  -------------------------------------------------------------------------------

We trace `est_tml` at return. The reported value is the mean of the
initial augmented contrast on the TMLE folds minus the targeted
contrast. The separate one-step call draws its own folds. We recompute
the three unnormalized scores at the final fits with the package's fixed
auxiliary Z regression. The recomputed value is the difference of their
sums. The last two columns compare the original standard error with a
diagnostic using those final scores.

## Prediction labels

The function `fit_nuisance_v` visits Z values in order of first
appearance. It sums the two weighted predictions, then names the first
separate prediction zero and the second one. We check the labels against
each row's prediction at observed Z. No labels were reversed in the
chapter fit.

We move records 10 and 11 to the beginning. Both have Z equal to one. We
fit twice in this order using the same random state. The second run
assigns the two predictions by Z value immediately before the label
assignment. We check that every initial augmented row agrees between
runs. The temporary traces are removed on return. The installed package
stays unchanged.

    original   moved   relabeled
  ---------- ------- -----------
           0      10           0
           0      10           0

                    theta         se   reported         low        high
  ----------- ----------- ---------- ---------- ----------- -----------
  reordered     -0.109852   0.051409   0.063734   -0.210611   -0.009092
  relabeled     -0.068600   0.051409   0.022482   -0.169360    0.032160

The first table counts reversed validation folds in the control and
treated outcome fits, respectively. Compare the two reordered fits to
isolate the labeling effect. Comparing the original and reordered runs
also changes who enters each fold.
