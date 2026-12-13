import ProfileInference.ForestSlice

/-! Consequence for the actual rate hypothesis in the Chapter 8
partialling-out theorem. Only interior profiles with w1 = 0, w2 = 1
are needed. Training randomness is unrestricted. -/

open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Forest
open PLR
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {x : Z → Profile} {A : Regression μ x}

def atom (u v : ℕ) : Profile := (0,1,u/1000,v/1000)

/-- Consequences of independent fair binary covariates and independent
uniform draws on [0,4] and [0,5] rounded to thousandths. -/
structure Design (A : Regression μ x) : Prop where
  mass : ∀ u v : ℕ, 0 < u → u < 4000 → 0 < v → v < 5000 →
    μ.real {z | x z = atom u v} = (1/2)*(1/2)*(1/4000)*(1/5000)
  treatment : ∀ w, A.m w = prob (Real.exp
    (-0.4 + 0.2*w.2.1 + 0.15*w.2.2.1 + 0.2*w.2.2.2 + 0.15*w.2.1*w.2.2.2))

omit [IsProbabilityMeasure μ] in
theorem Design.pointMass (h : Design A) {i j : ℕ} (hi : i ≤ 256) (hj : j ≤ 256) :
    μ.real {z | x z = point i j} = 1/80000000 := by
  have e : point i j = atom (1000 + 10*i) (1000 + 10*j) := by
    simp only [point,atom,coord,Prod.mk.injEq]
    push_cast
    exact ⟨trivial,trivial,by ring,by ring⟩
  rw [e, h.mass _ _ (by omega) (by omega) (by omega) (by omega)]
  norm_num

theorem atomRisk (A : Regression μ x) {q : Profile → ℝ} (good : Fit q) (w : Profile) :
    μ.real {z | x z = w} * (q w - A.m w)^2 ≤ mse A q := by
  have m : MeasurableSet {z | x z = w} := A.mx (measurableSet_singleton w)
  rw [← smul_eq_mul, ← integral_indicator_const _ m]
  apply integral_mono ((integrable_const _).indicator m) (errorLp A good).integrable_sq
  intro z
  by_cases hz : z ∈ {z | x z = w}
  · rw [Set.indicator_of_mem hz]
    change x z = w at hz
    simp only [hz,le_refl]
  · rw [Set.indicator_of_notMem hz]
    exact sq_nonneg _

theorem Design.riskFloor (h : Design A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : Ranger, Fit R.predict → δ ≤ mse A R.predict := by
  obtain ⟨ε,pos,gap⟩ := uniformGap
  refine ⟨1/80000000 * ε^2,by positivity,?_⟩
  intro R good
  obtain ⟨F,e⟩ := R.slice
  obtain ⟨i,j,hi,hj,d⟩ := gap F
  have m : A.m (point i j) = propensity i j := by
    rw [h.treatment]
    simp only [point,propensity,index,mul_one]
  have lower := atomRisk A good (point i j)
  rw [h.pointMass hi hj,m,e] at lower
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1/80000000)) lower
  simpa only [sq_abs] using pow_le_pow_left₀ pos.le d 2

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : ℕ → Ω → Z} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {Y : Regression μ x}

/-- Even the consistency condition in PLR.Rates fails. The treatment
learner may choose completely different trees at each sample size. -/
theorem noForestRates (h : Design A) (L : Predictor A split k) (M : Predictor Y split k)
    (fixed : ∀ n t, ∃ R : Ranger, L.pred n t = R.predict) : ¬ Rates P U L M := by
  intro rates
  obtain ⟨δ,pos,bound⟩ := h.riskFloor
  have lim := tendstoInMeasure_iff_dist.mp rates.left δ pos
  have bad (n : ℕ) : {t | δ ≤ dist (L.error U n t) ((0 : Ω → ℝ) t)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero]
    apply le_trans _ (le_abs_self _)
    unfold Predictor.error
    generalize ATT.block U (ATT.training k split n) t = b
    obtain ⟨R,e⟩ := fixed n b
    rw [e]
    exact bound R (e ▸ L.good n b)
  simp only [bad,measure_univ] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

end
end CausalEconometrics.Forest
