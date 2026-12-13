# Run the additive Julia port on the same numerical rows as the R vignette.
using DidInterference, DataFrames, LinearAlgebra, GLM
BLAS.set_num_threads(1)

function read_panel(path)
    lines = readlines(path)
    names = Symbol.(split(first(lines), '\t'))
    data = [parse.(Float64, split(l, '\t')) for l in lines[2:end]]
    d = DataFrame(permutedims(reduce(hcat, data)), names)
    for field in [:muni_ID, :year, :G_it]
        d[!, field] = Int.(d[!, field])
    end
    d
end

function reproduce(path, outpath)
    panel = read_panel(path)
    covs = [:latitude, :longitude, :area, :forest_2007, :baseline_share,
            :nbr_area, :nbr_forest_2007, :nbr_baseline_share]
    baseline = select(panel[panel.year .== 2007,:], :muni_ID, :share_def_pp => :pre)
    open(outpath * ".rows", "w") do stream
        println(stream,"g\tyear\tmuni_ID\tsignal\tfit1")
    end
    open(outpath * ".coef", "w") do stream
        println(stream,"g\tyear\tterm\tcoefficient")
    end
    open(outpath,"w") do f
        println(f,"g\tyear\tn\testimate\tse")
        for g in 0:1
            fit = did_int_staggered(panel; yname=:share_def_pp,time=:year,id=:muni_ID,
                cohort=:cohort,exposure=:G_it,g=g,covariates=covs,pre_period=2007,
                cohorts=[2008],times=2008:2011,trim=.01)
            for (k,c) in enumerate(eachrow(fit.per_cell))
                ids = Int.(fit.cell_ids[k])
                at = leftjoin(DataFrame(muni_ID=ids), panel[panel.year .== c.time,:],
                             on=:muni_ID,order=:left)
                at = leftjoin(at,baseline,on=:muni_ID,order=:left)
                at.dy = at.share_def_pp - at.pre
                treated = (at.cohort .== 2008) .& (at.G_it .== g)
                reg = lm(term(:dy) ~ sum(term.(covs)), at[treated,:])
                pred = predict(reg,at)
                open(outpath * ".rows","a") do stream
                    for i in eachindex(ids)
                        line = (g,c.time,ids[i],fit.influence[k][i]+c.estimate,pred[i])
                        println(stream,join(line,'\t'))
                    end
                end
                open(outpath * ".coef","a") do stream
                    for (name,b) in zip(coefnames(reg),coef(reg))
                        println(stream,join((g,c.time,name,b),'\t'))
                    end
                end
                println(f,join((g,c.time,c.n_total,c.estimate,c.se),'\t'))
            end
            a = fit.agg.simple
            println(f,join((g,0,sum(fit.per_cell.n_total),a.estimate,a.se),'\t'))
        end
    end
end

reproduce(ARGS...)
