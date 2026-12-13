# Build the instrumented sampler in an isolated library. The installed
# package and the R book's cache remain unchanged.
bcfLibrary <- function(baseVariance=FALSE) {
  root <- Sys.getenv("BCF_TRACE", tempfile("bcf-trace-"))
  if (baseVariance) root <- paste0(root,"-base")
  dir.create(root, recursive=TRUE, showWarnings=FALSE)
  root <- normalizePath(root)
  dest <- file.path(root, "lib")
  dir.create(dest, showWarnings=FALSE)
  archive <- Sys.getenv("BCF_ARCHIVE", file.path(root,"bcf_2.0.2.tar.gz"))
  if (!file.exists(archive)) {
    path <- "https://cran.r-project.org/src/contrib/"
    for (folder in c("", "Archive/bcf/")) {
      url <- paste0(path,folder,"bcf_2.0.2.tar.gz")
      if (isTRUE(try(download.file(url,archive,quiet=TRUE)==0L,silent=TRUE))) break
    }
  }
  hash <- strsplit(system2("sha256sum", shQuote(archive), stdout=TRUE)," ")[[1]][1]
  stopifnot(hash=="44ba07cbb4a7216de3958c1736987b3160a113edea4efcd71f620f77603ae228")
  src <- tempfile("src-",tmpdir=root)
  dir.create(src)
  untar(archive, exdir=src)
  pkg <- file.path(src,"bcf")
  file <- file.path(pkg,"src","bcf_clean_overpar.cpp")
  cpp <- readLines(file,warn=FALSE)
  if (baseVariance) {
    at <- grep("ssq += mm*mm/(pi_con.tau*pi_con.tau)",cpp,fixed=TRUE)
    stopifnot(length(at)==1L)
    cpp[at] <- sub("(pi_con.tau*pi_con.tau)",
                   "(con_sd*con_sd/ntree_con)",cpp[at],fixed=TRUE)
  }
  at <- grep("delta_con = gen.gamma",cpp,fixed=TRUE)
  stopifnot(length(at)==1L)
  cpp[at] <- paste("      double prev_delta = delta_con;", cpp[at],
    '      Rprintf("priorTrace %.17g %.17g %.17g %.17g\\n",prev_delta,ssq,endnode_count,delta_con);',
    sep="\n")
  key <- unname(tools::md5sum(file)) # also check the patched source below
  writeLines(cpp,file)
  key <- c(hash,key,unname(tools::md5sum(file)),R.version.string)
  stamp <- file.path(root,"trace-version")
  if (!file.exists(stamp) || !identical(readLines(stamp),key) ||
      !file.exists(file.path(dest,"bcf","DESCRIPTION"))) {
    log <- file.path(root,"build.log")
    unlink(file.path(pkg,"MD5"))
    status <- system2(file.path(R.home("bin"),"R"),
      c("CMD","INSTALL","--no-multiarch","--no-docs","--no-html",
        "-l",shQuote(dest),shQuote(pkg)),
      env="MAKEFLAGS=-j4",stdout=log,stderr=log)
    if (status != 0L) stop(paste(tail(readLines(log),20),collapse="\n"))
    writeLines(key,stamp)
  }
  unlink(src,recursive=TRUE)
  dest
}
