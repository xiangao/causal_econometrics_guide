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

Take a given W. Draw Z as if we gave treatment a. Whose M do we use? We
draw M independently from the marginal distribution we would have with
treatment c at this W. We average the response over the two independent
draws and then over W. For the usual total effect we would keep Z and M
together in each arm.

          IDE         IIE       total         ATE
  ----------- ----------- ----------- -----------
    -0.073988   -0.024588   -0.098576   -0.083389

What if I gave one observation a little more weight? To get the
derivative of the direct contrast I add a little mass there and scale
the original distribution down to keep the sum at one. I also tried
adding and subtracting 1e-8 to get a central difference. Over the 122
observations with positive probability I get a maximum absolute
difference of 1.544e-07 from the analytic derivative. I used the true
probabilities for the covariance matrix below. Reading across we have
the baseline mean, the outcome residual and the corrections for Z and
the mediator.

                W          Y           Z           M
  --- ----------- ---------- ----------- -----------
  W     0.0023617   0.000000   0.0000000   0.0000000
  Y     0.0000000   3.659401   0.0000000   0.0000000
  Z     0.0000000   0.000000   0.0270460   0.0035162
  M     0.0000000   0.000000   0.0035162   0.0056558

Suppose we just added the diagonal. We’d miss the covariance between the
Z and mediator corrections since we use some of the same controls in
both. It is nonzero here. Add up the whole matrix to get the variance
for one observation. At 1,000 I get a reference standard error of
0.06084.

## Population logistic regressions

I first worked out where I would expect the logits to take us with a
very large sample. I solved the population score equations with additive
terms for Y on M, Z, A and W, A on M and W and Z on A, M and W. I know I
got the logits for A on W and Z on A and W right since I used them to
generate the data. So I get zero on average for the Z correction. Adding
the mediator correction to the baseline prediction and averaging gives
me the standardized fitted response. I tried the outcome correction as
it stands and divided by its mean weight as in the limit with large
folds. Here we assume we get to these score roots and the auxiliary fits
are stable. We haven’t checked that the software converges.

  -------------------------------------------------------------------------------------
                   mass        truth       plugin          raw   normalized        bias
  --------- ----------- ------------ ------------ ------------ ------------ -----------
  treated     0.9948717    0.6234494    0.6353508    0.6269757    0.6269325   0.0034832

  control     0.9985132    0.6974372    0.6904603    0.6988147    0.6988271   0.0013900

  IDE                NA   -0.0739878   -0.0551095   -0.0718390   -0.0718946   0.0020932
  -------------------------------------------------------------------------------------

I called the average outcome weight Mass. For the plug-in I averaged the
fitted outcome using the true product distribution. I subtracted the
truth from the normalized answer for the bias. Another way I checked
this was to multiply the error in the weight by the outcome residual and
average. For the direct contrast remember to normalize each mean
separately.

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

I put observations 10 and 11 first. Both have Z equal to one. I ran the
fit twice this way starting from the same random state. The second time
I put the two predictions in order by Z just before assigning the
labels. I checked every initial augmented row for agreement. We remove
the temporary traces on return. I didn’t change the installed package.

    original   moved   relabeled
  ---------- ------- -----------
           0      10           0
           0      10           0

                    theta         se   reported         low        high
  ----------- ----------- ---------- ---------- ----------- -----------
  reordered     -0.109852   0.051409   0.063734   -0.210611   -0.009092
  relabeled     -0.068600   0.051409   0.022482   -0.169360    0.032160

Where in the first table did we get reversals? We count validation folds
separately for the control and treated outcome regressions in that
order. To see what the labels do compare the two fits after I changed
the order. If you compare with the original fit you also change who goes
into which fold.