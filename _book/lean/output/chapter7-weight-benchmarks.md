We use the Lalonde data and the same balance equations as the
entropy-balancing example. The first column of the design matrix is the
intercept, so balancing this column makes the control weights sum to
one. We solve two optimization problems. For each, a numerical solver
selects candidate rows. We then compute the weights and verify the
optimality conditions with exact rational arithmetic on the stored
covariate values.

    library(gmp)
    data("lalonde", package = "MatchIt")
    features <- model.matrix(~ age + educ + race + married + nodegree + re74 + re75,
                             data = lalonde)
    treated <- lalonde$treat == 1
    controls <- features[!treated, , drop = FALSE]
    n <- nrow(controls)
    X <- as.bigq(controls)
    target <- t(as.bigq(features[treated, , drop = FALSE])) %*% as.bigq(rep(1, sum(treated))) /
      sum(treated)
    ones <- as.bigq(rep(1, n))

### Largest minimum weight

Each of the 281 white controls must receive at least the proposed floor.
Their total weight must equal the treated share, 18/185. Dividing that
share by the number of white controls gives an upper bound. Lean proves
this inequality in `indicatorFloorCertificate`. To attain it, give every
control the floor and solve for nonnegative increments on a subset of
rows. We drop the white-indicator equation only while solving the square
system and then check all nine equations.

    floor_bound <- as.bigq(sum(treated & lalonde$race == "white"),
                           sum(treated) * sum(!treated & lalonde$race == "white"))
    floor_fit <- lpSolve::lp("max", c(numeric(n), 1),
                            cbind(t(controls), colSums(controls)),
                            rep("=", ncol(controls)), colMeans(features[treated, ]))
    stopifnot(floor_fit$status == 0)
    extra <- which(head(floor_fit$solution, n) > 1e-8)
    floor_weights <- ones * floor_bound
    remaining <- target - t(X) %*% floor_weights
    keep <- which(colnames(controls) != "racewhite")
    B <- t(X[extra, keep])
    increment <- solve(t(B) %*% B, t(B) %*% remaining[keep])
    floor_weights[extra] <- floor_weights[extra] + increment
    stopifnot(all(increment > 0), min(floor_weights) == floor_bound,
              all(t(X) %*% floor_weights == target))
    cat("Maximum floor =", as.character(floor_bound), "=", as.numeric(floor_bound),
        "\nRows receiving extra weight =", which(!treated)[extra], "\n")

    ## Maximum floor = 18/51985 = 0.0003462537 
    ## Rows receiving extra weight = 226 254 381 462 533 560 572 584

### Largest effective sample size

We minimize the sum of squared weights under the same constraints. We
scale the covariates for the numerical quadratic program, then use the
original units for every exact calculation. On the rows with positive
candidate weights, we solve the normal equations for the feature
coefficients. Lean’s `minimumSquaredBalance` applies if the positive
part of the resulting linear score gives weights that meet every balance
constraint.

    scaled <- features
    scaled[, -1] <- scale(features[, -1])
    C <- scaled[!treated, , drop = FALSE]
    qp <- quadprog::solve.QP(diag(n), numeric(n), cbind(C, diag(n)),
                             c(colMeans(scaled[treated, ]), numeric(n)), meq = ncol(C))
    active <- which(qp$solution > 1e-10)
    U <- X[active, , drop = FALSE]
    coef <- solve(t(U) %*% U, target)
    weights <- X %*% coef
    weights[weights < 0] <- as.bigq(0)
    stopifnot(all(t(X) %*% weights == target),
              identical(which(as.logical(weights > 0)), active))
    ess <- 1 / sum(weights^2)
    cat("Positive weights =", length(active), "\nMaximum ESS =", as.numeric(ess), "\n")

    ## Positive weights = 182 
    ## Maximum ESS = 108.6422

These benchmarks describe the measured covariates and fixed weights.
Interpreting effective sample size as precision for the weighted control
mean requires independent control outcomes with common variance.
