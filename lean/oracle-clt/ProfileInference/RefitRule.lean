import ProfileInference.LogisticSteps
import ProfileInference.DualCertificate
import ProfileInference.NumericalCoverage

open Filter MeasureTheory
open scoped Topology Classical
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

/-- An arbitrary proposed logistic fit and an arm-specific quantile
fit with a candidate dual vector. The arm inputs are sample size,
frequencies, membership, signed outcomes and fitted arm probabilities. -/
structure Proposal (I J K : Type*) where
  beta : ℕ → (I → ℝ) → J → ℝ
  arm : ℕ → (I → ℝ) → (I → ℝ) → (I → ℝ) → (I → ℝ) → (K → ℝ) × (I → ℝ)

def tolerance (n : ℕ) := (max 1 (n:ℝ))⁻¹

theorem tolerancePos (n : ℕ) : 0 < tolerance n :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem toleranceRate :
    Tendsto (fun n => Bootstrap.root n * tolerance n) atTop (𝓝 0) := by
  apply (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have le : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  simp only [Pi.inv_apply,Function.comp_apply,Bootstrap.root,tolerance,max_eq_right le]
  rw [← mul_inv_cancel_left₀ (Real.sqrt_pos.mpr pos).ne' ((Real.sqrt n)⁻¹),
    ← mul_inv,Real.mul_self_sqrt pos.le]

variable {I J K : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Fintype K]
    {a y q p : I → ℝ} {L : ℝ} {z : I → J → ℝ} {x : I → K → ℝ}

namespace Proposal

/-- The rule can start with no fitted coefficients or dual information. -/
def zeros : Proposal I J K where
  beta _ _ := 0
  arm _ _ _ _ _ := (0,0)

def propensity (r : Proposal I J K) (z : I → J → ℝ) (a : I → ℝ) (n : ℕ) (q : I → ℝ) :=
  if ‖score z a (q,r.beta n q)‖ ≤ tolerance n then r.beta n q
  else LogisticSteps.fit z a q (tolerance n)

def quantile (r : Proposal I J K) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (n : ℕ) (E : I → (J → ℝ) → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  let c := r.arm n v.1 a y (fun i => E i v.2)
  if L = 1 ∨ Certificate x y (level L) (mass E a v) c.1 c.2 (tolerance n) then c.1
  else DualSteps.fit x y (mass E a v) (level L) (tolerance n)

/-- The logistic fit is shared across both arms and both outcome signs. -/
def refit (r : Proposal I J K) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (n : ℕ) (q : I → ℝ) : Solution J K :=
  let b := r.propensity z a n q
  ⟨b,r.quantile x a y L n (treatedProb z) (q,b),
    r.quantile x (1-a) (-y) L n (untreatedProb z) (q,b)⟩

variable (r : Proposal I J K)

omit [Fintype K] in
theorem keepBeta (n : ℕ) (pass : ‖score z a (q,r.beta n q)‖ ≤ tolerance n) :
    r.propensity z a n q = r.beta n q := ite_eq_left pass

omit [Fintype J] [LinearOrder J] in
theorem keepQuantile (n : ℕ) (E : I → (J → ℝ) → ℝ) (b : J → ℝ)
    (pass : let c := r.arm n q a y (fun i => E i b)
            L = 1 ∨ Certificate x y (level L) (mass E a (q,b)) c.1 c.2 (tolerance n)) :
    r.quantile x a y L n E (q,b) = (r.arm n q a y (fun i => E i b)).1 :=
  ite_eq_left pass

omit [Fintype J] [LinearOrder J] in
theorem quantileChecked (x : I → K → ℝ) (y : I → ℝ) (n : ℕ)
    (E : I → (J → ℝ) → ℝ) (b : J → ℝ)
    (probability : ∀ i, 0 < E i b ∧ E i b < 1)
    (nn : ∀ i, 0 ≤ q i) (arm : ∀ i, 0 ≤ a i) (hL : 1 ≤ L) :
    Checked x y L (mass E a (q,b)) (r.quantile x a y L n E (q,b)) (tolerance n) := by
  simp only [quantile]
  split
  · rename_i good
    exact good.imp_right fun h => ⟨_,h⟩
  · apply DualSteps.checked _ _ _ hL (tolerancePos _)
    intro i
    exact mul_nonneg (mul_nonneg (nn i) (arm i))
      (div_nonneg (sub_nonneg.mpr (probability i).2.le) (probability i).1.le)

theorem accurate (z : I → J → ℝ) (x : I → K → ℝ) (y : I → ℝ) (n : ℕ)
    (nn : ∀ i, 0 ≤ q i) (bin : ∀ i, a i = 0 ∨ a i = 1) (hL : 1 ≤ L) :
    Accurate z x a y L (r.refit z x a y L n q) q (tolerance n) := by
  let b := r.propensity z a n q
  have pr (i) : 0 < prob z b i ∧ prob z b i < 1 :=
    ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩
  refine ⟨?_,r.quantileChecked x y n (treatedProb z) b pr nn ?_ hL,
    r.quantileChecked x (-y) n (untreatedProb z) b ?_ nn ?_ hL⟩
  · simp only [refit,propensity]
    split
    · assumption
    · exact LogisticSteps.accurate z bin nn (tolerancePos _)
  · intro i
    rcases bin i with h|h <;> simp [h]
  · exact fun i => ⟨sub_pos.mpr (pr i).2,sub_lt_self _ (pr i).1⟩
  · intro i
    rcases bin i with h|h <;> simp [h]

variable {Ω : Type*} [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}

theorem precision (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (x : I → K → ℝ) (y : I → ℝ) (hL : 1 ≤ L) :
    Precision P U z x a y L p (r.refit z x a y L) := by
  have nn : ∀ᶠ q in 𝓝 p, ∀ i, 0 ≤ q i := eventually_all.mpr fun i =>
    ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (design.positive i))).mono
      fun _ hq => le_of_lt hq
  apply Precision.ofLocal h hp toleranceRate
  filter_upwards [tendsto_snd.eventually nn] with t ht
  exact r.accurate z x y _ ht design.binary hL

theorem coverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (lo : Reference z x a (-y) L p) (hi : Reference z x a y L p)
    (vl : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (-(endpoint z x a (-y) L)) p) ≠ 0)
    (vu : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (endpoint z x a y L) p) ≠ 0) :
    Bootstrap.NumericalGuarantees P U p (-(endpoint z x a (-y) L p)) (endpoint z x a y L p)
      (-(result z x a (-y) L (r.refit z x a (-y) L)))
      (result z x a y L (r.refit z x a y L)) :=
  numericalCoverage h hp design lo hi (r.precision h hp design x _ lo.level_ok)
    (r.precision h hp design x _ hi.level_ok) vl vu

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty I] {f : I → H}

/-- Under correct specification, the finite rule targets the profile
bounds. There is no convergence hypothesis on the starting proposals. -/
theorem specifiedCoverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ)
    (design : Design (z ∘ f) a p)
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
    Bootstrap.NumericalGuarantees P U p
      (-(Bootstrap.endpoint f a (-y) L p)) (Bootstrap.endpoint f a y L p)
      (-(result (z ∘ f) (x ∘ f) a (-y) L (r.refit (z ∘ f) (x ∘ f) a (-y) L)))
      (result (z ∘ f) (x ∘ f) a y L (r.refit (z ∘ f) (x ∘ f) a y L)) :=
  numericalSpecifiedCoverage h hp z x design.positive design.rank design.binary design.treated
    design.untreated overlap truth hL ty tn cy cn (r.precision h hp design _ _ hL)
    (r.precision h hp design _ _ hL) vl vu

end Proposal
end
end CausalEconometrics.Regression
