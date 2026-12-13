using TVHTE, DelimitedFiles, Random, LinearAlgebra
BLAS.set_num_threads(1)

function check_port(panel, p)
    T, J = Int.(p[1:2])
    theta = (rho_Y=p[3], rho_delta=p[4], sigma_U2=p[5], sigma_eps2=p[6])
    prior = (mu_alpha=p[7], mu_delta0=p[8], sigma_alpha2=p[9],
             sigma_delta0_2=p[10], cov_alpha_delta=p[11])
    fit = (; theta, prior, T, J, beta=[p[12]])
    y = panel[:, 3:T+2]
    x = reshape(panel[:, T+3:end], size(panel,1), T, 1)
    fb = fit_feedback(y, panel[:,1], x, panel[:,2])
    diff = maximum(abs, [collect(fb.coef); fb.sigma_eta] - p[13:16])
    @assert diff < 1e-11
    n, start, seed = 250, 3, 904
    cf(t) = simulate_counterfactual(fit, fb, t; N_star=n, Y0_star=zeros(n),
                                     X0_star=zeros(n), seed=seed)
    treated, control = cf(start), cf(Inf)
    @assert keys(treated) == (:Y, :X, :lambda, :t0)
    @assert treated.lambda == control.lambda
    Random.seed!(seed)
    randn(n, 2)
    eps = randn(n, J) .* sqrt(theta.sigma_eps2)
    delta = zeros(n, T)
    delta[:, start] = treated.lambda[:, 2]
    for k in 1:J
        delta[:, start+k] = theta.rho_delta * delta[:, start+k-1] + eps[:, k]
    end
    total = treated.Y - control.Y
    dx = (treated.X - control.X)[:, :, 1]
    lag(a) = hcat(zeros(n), a[:,1:end-1])
    g, h = fb.coef.gamma_Y, fb.coef.gamma_X
    errx = maximum(abs, dx - g*lag(total) - h*lag(dx))
    erry = maximum(abs, total - theta.rho_Y*lag(total) - delta - fit.beta[1]*dx)
    @assert max(errx, erry) < 1e-11
    println("Julia maximum errors, feedback fit / X path / Y path = ",
            join(round.([diff, errx, erry], sigdigits=3), " / "))
end

check_port(readdlm(ARGS[1], ',', Float64), vec(readdlm(ARGS[2], ',', Float64)))
