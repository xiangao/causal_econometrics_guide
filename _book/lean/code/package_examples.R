# Replay only the seven example blocks, never the installation instructions.
package_examples <- function(root = "~/projects/books/causal_econometrics_guide") {
  src <- readLines(file.path(root, "package-ecosystem.qmd"), warn = FALSE)
  start <- which(src == "```r")
  stopifnot(length(start) == 7L)
  blocks <- lapply(start, function(i) {
    k <- min(which(seq_along(src) > i & src == "```"))
    src[(i+1):(k-1)]
  })
  e <- new.env(parent = globalenv())
  run <- function(i) eval(parse(text = blocks[[i]]), e)
  adjust <- run(1)
  stopifnot(length(adjust) == 1L, identical(as.character(adjust[[1]]), "X"))
  plot <- ggplot2::ggplot_build(run(2))
  stopifnot(length(plot$data) > 0L)
  expected <- run(3)
  stopifnot(expected == "\\sum_{M}P(M|A)\\left(\\sum_{A}P(Y|A,M)P(A)\\right)")
  links <- igraph::ends(e$g, igraph::E(e$g))
  # Keep the vertex ordering fixed while permuting the actual edge table.
  perms <- as.matrix(expand.grid(rep(list(1:4), 4)))
  perms <- perms[apply(perms, 1, function(r) !anyDuplicated(r)), ]
  code <- blocks[[3]]
  identify <- parse(text = code[which(startsWith(code, "edge_ends")):length(code)])
  fixed <- apply(perms, 1, function(ord) {
    edges <- links[ord,]
    e$g <- igraph::graph_from_data_frame(as.data.frame(edges), directed = TRUE,
                                        vertices = data.frame(name = c("A","M","Y")))
    out <- eval(identify, e)
    stopifnot(all(e$edge_ends == edges), sum(e$confounded) == 2L, identical(out, expected))
    all(which(e$confounded) == c(2L,4L))
  })
  stopifnot(length(fixed) == 24L, sum(fixed) == 4L)
  set.seed(2026)
  e$df <- local({
    id <- rep(1:100, each = 6)
    year <- rep(1:6, 100)
    x <- rnorm(600)
    z <- rnorm(600)
    x_endo <- z + rnorm(600)
    pop <- sample(50:100, 600, replace = TRUE)
    y <- rpois(600, pop * exp(.3*x + .2*x_endo))
    data.frame(id,year,x,z,x_endo,pop,y)
  })
  eval(parse(text = blocks[[4]])[[1L]], e)
  fix <- lapply(parse(text = blocks[[4]])[-1L], function(call) eval(call, e))
  stopifnot(all(vapply(fix, function(m) all(is.finite(coef(m))), logical(1))))
  utils::data("mpdta", package = "did", envir = e)
  event <- run(5)
  stopifnot(nrow(event) > 0, all(is.finite(event$estimate)))
  e$data <- local({
    x <- rnorm(2000)
    z <- rnorm(2000)
    cbind(X = x, Z = z, Y = x+z+rnorm(2000))
  })
  run(6)
  algorithms <- vapply(c("pc_fit","ges_fit","fci_fit","rfci_fit"),
                        function(n) class(e[[n]])[1L], character(1))
  stopifnot(all(algorithms != "NULL"))
  set.seed(1234)
  e$df <- local({
    x <- rnorm(10000)
    m <- .5*x + rnorm(10000)
    data.frame(x,m,y = .7*m + .3*x + rnorm(10000))
  })
  sem <- run(7)
  estimates <- setNames(sem$est, sem$label)[c("c","indirect","total")]
  stopifnot(abs(estimates[3] - coef(lm(y ~ x, e$df))[2]) < 1e-7)
  list(edges = nrow(perms), fixed = sum(fixed), layers = length(plot$data),
       regressions = length(fix), events = nrow(event), algorithms = algorithms,
       paths = estimates)
}
