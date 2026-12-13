import ProfileInference.Tables
import ProfileInference.Specification

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.Regression
noncomputable section

variable {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] [Fintype J] [Fintype K]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ} {L : ℝ}

/-- The empirical distribution refits both regressions. The derivative
includes the propensity and the normalization in each arm. -/
theorem conditionalRefit (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (fits : Regular z x a y L p) :
    Bootstrap.Consistent P (Bootstrap.kernel P U p (endpoint z x a y L))
      (gaussianReal 0 (Bootstrap.spread P U (Bootstrap.category p)
        (fderiv ℝ (endpoint z x a y L) p))) :=
  Bootstrap.localConsistency h hp (fits.smooth design)

/-- The two signs use a single study and a common set of 1,000
resamples. This conclusion targets the population regression values.
Identification of sharp bounds is a separate specification condition. -/
theorem regressionCoverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (lo : Regular z x a (-y) L p) (hi : Regular z x a y L p)
    (vl : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (-(endpoint z x a (-y) L)) p) ≠ 0)
    (vu : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (endpoint z x a y L) p) ≠ 0) :
    Bootstrap.Guarantees P U p (-(endpoint z x a (-y) L)) (endpoint z x a y L) :=
  Bootstrap.localCoverage h hp (lo.smooth design).neg (hi.smooth design) vl vu

open ProfileInference

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty I] {f : I → H}

/-- Target the profile-by-profile bounds with resamples fitted by
shared-coefficient regressions. Neither regression is saturated in general.
The four conditional quantile specifications suffice without a separate
assumption on the rank of the tied quantile rows. -/
theorem specifiedCoverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ)
    (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor (z ∘ f)))
    (bin : ∀ i, a i = 0 ∨ a i = 1) (tr : ∃ i, a i = 1) (co : ∃ i, a i = 0)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      Bootstrap.total (Bootstrap.selected f a u) p < Bootstrap.total (Bootstrap.group f u) p)
    {d : J → ℝ} (truth : ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (hL : 1 ≤ L)
    (ty : Specified f x a y L p) (tn : Specified f x a (-y) L p)
    (cy : Specified f x (1-a) y L p) (cn : Specified f x (1-a) (-y) L p)
    (vl : Bootstrap.spread P U (Bootstrap.category p)
      (fderiv ℝ (-(endpoint (z ∘ f) (x ∘ f) a (-y) L)) p) ≠ 0)
    (vu : Bootstrap.spread P U (Bootstrap.category p)
      (fderiv ℝ (endpoint (z ∘ f) (x ∘ f) a y L) p) ≠ 0) :
    let A := Bootstrap.samples 1000 U p (-(endpoint (z ∘ f) (x ∘ f) a (-y) L))
    let C := Bootstrap.samples 1000 U p (endpoint (z ∘ f) (x ∘ f) a y L)
    let cov := Bootstrap.coverage (Bootstrap.repeated P 1000)
      (-(Bootstrap.endpoint f a (-y) L p)) (Bootstrap.endpoint f a y L p)
    Bootstrap.AtLeast (949/1001) (fun n => cov (fun ω => Bootstrap.type7 (1/40) (A n ω))
      (fun ω => Bootstrap.type7 (39/40) (C n ω))) ∧
    Bootstrap.AtLeast (951/1001) (fun n => cov (fun ω => Bootstrap.order 24 (A n ω))
      (fun ω => Bootstrap.order 975 (C n ω))) := by
  have design : Design (z ∘ f) a p :=
    ⟨⟨pos,rank,d,trueScore truth (fun u => (overlap u).1.trans (overlap u).2)⟩,bin,tr,co⟩
  have cy' : Specified f x (1-a) (-(-y)) L p := by rwa [neg_neg]
  have cov := Bootstrap.localCoverage (F := -(endpoint (z ∘ f) (x ∘ f) a (-y) L)) h hp
    (specifiedSmooth design tn cy').neg
    (specifiedSmooth design ty cn) vl vu
  have lo : (-(endpoint (z ∘ f) (x ∘ f) a (-y) L)) p = -(Bootstrap.endpoint f a (-y) L p) :=
    congrArg Neg.neg (endpointAgreement design hL overlap truth tn cy')
  unfold Bootstrap.Guarantees at cov
  rw [lo,endpointAgreement design hL overlap truth ty cn] at cov
  exact cov

end
end CausalEconometrics.Regression
