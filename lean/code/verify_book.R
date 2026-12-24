# Run from the proof project root. Source discovery follows the project's
# single-line namespace and explicit public theorem or lemma declarations.
declarations <- function(path) {
  src <- readLines(path, warn = FALSE, encoding = "UTF-8")
  public <- grep("^(theorem|lemma) ", src)
  if (!length(public)) return(NULL)
  names <- character(length(src))
  stack <- character()
  for (i in sort(c(public, grep("^(namespace|end) ", src)))) {
    tokens <- strsplit(src[i], "[[:space:]]+")[[1]]
    if (tokens[1] == "namespace") {
      stack <- c(stack, tokens[2])
    } else if (tokens[1] == "end") {
      if (length(stack) && tail(stack,1) == tokens[2]) stack <- head(stack,-1)
    } else {
      names[i] <- paste(c(stack,tokens[2]), collapse = ".")
    }
  }
  data.frame(source = path, line = public, theorem = names[public])
}

proof_sources <- function() {
  files <- function(d) list.files(d, "[.]lean$", full.names = TRUE)
  list(main = c(files("CausalEconometricsLean"), "CausalEconometricsLean.lean"),
       companion = c(files("oracle-clt/ProfileInference"),
                     "oracle-clt/ProfileInference.lean","oracle-clt/OracleCLT.lean"),
       pag = "code/pag.lean")
}

lean_check <- function(lib, records) {
  old <- getwd()
  on.exit(setwd(old))
  if (lib == "companion") setwd("oracle-clt")
  root <- switch(lib, main = "CausalEconometricsLean",
                 companion = "ProfileInference", pag = "code.pag")
  query <- tempfile(fileext = ".lean")
  writeLines(c(paste("import", root), paste("#print axioms", records$theorem)), query)
  ans <- system2("lake", c("env","lean","-j1",shQuote(query)), stdout = TRUE, stderr = TRUE)
  if (!is.null(attr(ans,"status"))) stop(paste(tail(ans, 30),collapse="\n"))
  ans
}

audit_output <- function(records, text) {
  stopifnot(!any(grepl("error:|sorryAx", text)))
  pattern <- "'([^\n]+?)' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)"
  txt <- paste(text, collapse = "\n")
  entries <- regmatches(txt, gregexpr(pattern, txt, perl = TRUE))[[1]]
  names <- sub(pattern, "\\1", entries, perl = TRUE)
  stopifnot(!anyDuplicated(names), identical(sort(names), sort(records$theorem)))
  ax <- sub(pattern, "\\2", entries, perl = TRUE)
  ax <- sub("^depends on axioms: \\[", "", sub("\\]$", "", ax))
  ax <- gsub("[[:space:]]", "", sub("^does not depend on any axioms$", "", ax))
  axioms <- c("propext","Classical.choice","Quot.sound")
  stopifnot(all(unlist(strsplit(ax, ",")) %in% axioms))
  for (item in axioms)
    records[[item]] <- grepl(item,ax[match(records$theorem,names)],fixed=TRUE)
  records
}

proof_audit <- function(workers = as.integer(Sys.getenv("BOOK_AUDIT_WORKERS", "4"))) {
  stopifnot(length(workers) == 1L, is.finite(workers), workers >= 1L)
  old <- Sys.getenv("LEAN_NUM_THREADS", unset = NA_character_)
  on.exit(if (is.na(old)) Sys.unsetenv("LEAN_NUM_THREADS") else Sys.setenv(LEAN_NUM_THREADS=old))
  Sys.setenv(LEAN_NUM_THREADS = 1)
  sources <- proof_sources()
  audit <- function(lib) {
    records <- do.call(rbind,lapply(sources[[lib]], declarations))
    stopifnot(!anyDuplicated(records$theorem))
    # Keep each main-library shard small. Each Lean process uses one worker.
    shards <- if (lib == "main") 4L else 1L
    jobs <- split(records, seq_len(nrow(records)) %% shards)
    run <- function(job) audit_output(job, lean_check(lib,job))
    parts <- parallel::mclapply(jobs,run,mc.cores=min(shards, workers))
    stopifnot(all(vapply(parts,is.data.frame,logical(1))))
    out <- do.call(rbind,parts)
    data.frame(library = lib, out[order(out$source,out$line),],row.names=NULL)
  }
  do.call(rbind,lapply(names(sources),audit))
}

chapter_audit <- function(book) {
  manifest <- readLines(file.path(book,"_quarto.yml"), warn = FALSE)
  paths <- sub("^ +- ", "", grep("^ +- [^ ]+[.]qmd$",manifest,value=TRUE))
  paths <- paths[!paths %in% c("index.qmd","references.qmd")]
  notes <- readLines("README.md",warn = FALSE)
  tab <- grep("^\\| \\[(Chapter |Appendix[.])",notes,value=TRUE)
  index <- sub("^.*_guide/([^/]+)[.]html.*$", "\\1.qmd", tab)
  counts <- as.integer(sub("^.*\\| ([0-9]+) \\|$", "\\1", tab))
  stopifnot(identical(paths,index),length(paths)==24L)
  labels <- lapply(paths,function(file) {
    src <- readLines(file.path(book,file), warn = FALSE)
    regmatches(src,gregexpr("(?<=\\{#)eq-[^}]+",src,perl=TRUE))
  })
  eqs <- lapply(labels,unlist,use.names=FALSE)
  stopifnot(!anyDuplicated(unlist(eqs)),all(lengths(eqs)==counts))
  data.frame(section = c(as.character(1:23),"Appendix"), manuscript = paths,
             displays = counts, labels = vapply(eqs,paste,collapse=" ",character(1)))
}
