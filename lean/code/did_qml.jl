import TVHTE
using DelimitedFiles, LinearAlgebra
BLAS.set_num_threads(1)

# Leave the package untouched. Compile an isolated copy with the same
# starting values, parameterization, optimizer and stopping tolerance.
module AverageLikelihood
using LinearAlgebra, Statistics
using Optim: optimize, BFGS, minimizer, converged, Options
import TVHTE: unit_design, unit_moments
src = joinpath(dirname(pathof(parentmodule(@__MODULE__).TVHTE)), "tvhte.jl")
raw = read(src,String)
@assert count("        -ll\n",raw)==count("loglik = -opt_res.minimum",raw)==1
adjusted = replace(raw,"        -ll\n"=>"        -ll/N\n",
    "loglik = -opt_res.minimum"=>"loglik = -N*opt_res.minimum")
include_string(@__MODULE__, adjusted, "average_tvhte.jl")
end

function run(panel, solver, suffix)
    f = solver(panel[:,2:5],panel[:,1]; t0=3,J=1,compute_se=false)
    @assert f.converged
    writedlm(ARGS[2]*suffix, [collect(f.theta); collect(f.prior); f.loglik])
    writedlm(ARGS[3]*suffix, hcat(f.lambda_hat, f.delta_path))
end
panel = readdlm(ARGS[1], ',', Float64)
try
    run(panel, TVHTE.tvhte, "full")
    println("Full original objective converged.")
catch err
    err isa AssertionError && occursin("isfinite",string(err)) || rethrow()
    println("Full original objective stopped with ",err)
end
run(panel[1:500,:], TVHTE.tvhte, "subset")
run(panel, AverageLikelihood.tvhte, "average")
