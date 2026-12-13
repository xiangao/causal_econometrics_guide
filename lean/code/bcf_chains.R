# Compare the same three initial seeds in isolated R sessions.
compareChains <- function(run, original, base) {
  path <- file.path(run,"chains")
  dir.create(path,showWarnings=FALSE)
  driver <- file.path(path,"chain.R")
  writeLines(c(
    'args <- commandArgs(TRUE)',
    'a <- readRDS("../input.rds")',
    'set.seed(as.integer(args[1]))',
    'suppressMessages(library(bcf,lib.loc=args[2]))',
    'stopifnot(normalizePath(find.package("bcf"))==file.path(args[2],"bcf"))',
    'f <- bcf(y=a$Y,z=a$D,x_control=a$X,x_moderate=a$X,pihat=a$p,',
    '  nburn=200,nsim=1000,n_chains=1,n_threads=1,no_output=TRUE,verbose=FALSE)',
    'saveRDS(list(seed=f$random_seed,ate=rowMeans(f$tau),surface=colMeans(f$tau)),args[3])'),
    driver)
  grid <- expand.grid(initial=42:44,method=c("package","base"),stringsAsFactors=FALSE)
  libraries <- c(package=original,base=base)
  one <- function(i) {
    lib <- libraries[[grid$method[i]]]
    key <- c(readLines(file.path(dirname(lib),"trace-version")),
             unname(tools::md5sum(c(driver,file.path(run,"input.rds")))))
    tag <- paste(grid$initial[i],grid$method[i],sep="-")
    stamp <- file.path(path,paste0(tag,".stamp"))
    dest <- file.path(path,paste0(tag,".rds"))
    trace <- file.path(path,paste0(tag,".txt"))
    if (!file.exists(stamp) || !identical(readLines(stamp),key) ||
        !file.exists(dest) || !file.exists(trace)) {
      cmd <- paste("cd",shQuote(path),"&& Rscript chain.R",grid$initial[i],
                   shQuote(lib),shQuote(dest),">",shQuote(trace),"2>&1")
      if (system(cmd)!=0) stop(paste(tail(readLines(trace),10),collapse="\n"))
      writeLines(key,stamp)
    }
    d <- readRDS(dest)
    lines <- grep("^priorTrace ",readLines(trace,warn=FALSE),value=TRUE)
    mult <- read.table(text=lines)[,5]
    stopifnot(length(mult)==1200L,length(d$ate)==1000L,all(is.finite(d$ate)),
              length(d$surface)==2000L,all(is.finite(d$surface)),all(mult>0))
    list(seed=d$seed,ate=d$ate,surface=d$surface,delta=mult[201:1200])
  }
  results <- parallel::mclapply(seq_len(nrow(grid)),one,mc.cores=6,mc.set.seed=FALSE)
  stopifnot(all(vapply(results,is.list,logical(1))))
  key <- vapply(results,function(x) as.numeric(x$seed),numeric(1))
  stopifnot(all(key[1:3]==key[4:6]),length(unique(key))==3)
  list(grid=grid,runs=results)
}
