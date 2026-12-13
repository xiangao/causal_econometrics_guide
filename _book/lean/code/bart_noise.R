# Build the instrumented sampler in an isolated library. The installed
# package and the R book's cache remain unchanged.
noiseLibrary <- function() {
  root <- Sys.getenv("BART_TRACE", tempfile("bart-trace-"))
  dir.create(root, recursive=TRUE, showWarnings=FALSE)
  root <- normalizePath(root)
  dest <- file.path(root, "lib")
  dir.create(dest, showWarnings=FALSE)
  archive <- Sys.getenv("BART_ARCHIVE", file.path(root,"BART_2.9.10.tar.gz"))
  if (!file.exists(archive)) {
    path <- "https://cran.r-project.org/src/contrib/"
    for (folder in c("", "Archive/BART/")) {
      url <- paste0(path,folder,"BART_2.9.10.tar.gz")
      if (isTRUE(try(download.file(url,archive,quiet=TRUE)==0L,silent=TRUE))) break
    }
  }
  hash <- strsplit(system2("sha256sum", shQuote(archive), stdout=TRUE)," ")[[1]][1]
  stopifnot(hash=="a70b64ef465e9fa6f267e1269ca9be14d39642f4c55361d57141a7d37f371e84")
  src <- tempfile("src-",tmpdir=root)
  dir.create(src)
  untar(archive, exdir=src)
  pkg <- file.path(src,"BART")
  file <- file.path(pkg,"src","cwbart.cpp")
  cpp <- readLines(file, warn=FALSE)
  at <- grep("gen.chi_square(n+nu)",cpp,fixed=TRUE)
  stopifnot(length(at)==1L)
  cpp[at] <- paste("      double q_noise = gen.chi_square(n+nu);",
                   sub("gen.chi_square(n+nu)","q_noise",cpp[at],fixed=TRUE),
                   '      Rprintf("noise %zu %.17g %.17g %.17g\\n",i,rss,q_noise,nu*lambda);',
                   sep="\n")
  key <- unname(tools::md5sum(file)) # also check the patched source below
  writeLines(cpp,file)
  key <- c(hash,key,unname(tools::md5sum(file)),R.version.string)
  stamp <- file.path(root,"trace-version")
  if (!file.exists(stamp) || !identical(readLines(stamp),key) ||
      !file.exists(file.path(dest,"BART","DESCRIPTION"))) {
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
