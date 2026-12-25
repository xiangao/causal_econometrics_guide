How much does one household matter for the estimate in Chapter 6? Leave
out a participant and we change whom we average over. Leave out a
control and we change how we predict untreated assets. We used one fit
to do all the deletions. Then for the biggest change in each group we
ran the control regression again as a check.

    data(pension, package="hdm")
    X <- model.matrix(~inc+age,pension)
    a <- pension$p401==1
    y <- pension$net_tfa
    control <- X[!a,,drop=FALSE]
    fit <- lm.fit(control,y[!a])
    gain <- y[a]-drop(X[a,]%*%fit$coefficients)
    estimate <- mean(gain)
    inverse <- solve(crossprod(control))
    leverage <- rowSums((control%*%inverse)*control)
    target_weight <- drop(control%*%inverse%*%colMeans(X[a,]))
    change <- numeric(length(a))
    change[a] <- (estimate-gain)/(sum(a)-1)
    change[!a] <- target_weight*fit$residuals/(1-leverage)
    for (arm in c(FALSE,TRUE)) {
      indices <- which(a==arm)
      j <- indices[which.max(abs(change[indices]))]
      keep <- seq_along(a)!=j
      refit <- lm.fit(X[!a & keep,],y[!a & keep])
      direct <- mean(y[a & keep]-drop(X[a & keep,]%*%refit$coefficients))
      stopifnot(abs(direct-estimate-change[j])<1e-7)
    }
    print(c(estimate=estimate, max_control=max(abs(change[!a])),
            max_participant=max(abs(change[a])),
            jackknife_se=sqrt((length(a)-1)*mean((change-mean(change))^2))))

    ##        estimate     max_control max_participant    jackknife_se
    ##      14160.2064       1245.2132        564.6768       2731.5943
