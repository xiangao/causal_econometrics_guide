import ProfileInference.Regular
import ProfileInference.Repeats
import ProfileInference.Thousand

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : I → ℝ}

/-- Coverage at one fixed level. Both endpoint estimates use the same
study and the same 1,000 independent resamples of its empirical law. -/
def Guarantees (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ) (F G : (I → ℝ) → ℝ) :=
  let A := samples 1000 U p F
  let C := samples 1000 U p G
  let prob := coverage (repeated P 1000) (F p) (G p)
  AtLeast (949/1001) (fun n => prob (fun ω => type7 (1/40) (A n ω))
    (fun ω => type7 (39/40) (C n ω))) ∧
  AtLeast (951/1001) (fun n => prob (fun ω => order 24 (A n ω)) (fun ω => order 975 (C n ω)))

theorem smoothCoverage (h : UniformSeeds P U) (hp : Weights p)
    {F G : (I → ℝ) → ℝ} {D E : (I → ℝ) →L[ℝ] ℝ}
    (mf : Measurable F) (mg : Measurable G)
    (df : HasStrictFDerivAt F D p) (dg : HasStrictFDerivAt G E p)
    (vf : spread P U (category p) D ≠ 0) (vg : spread P U (category p) E ≠ 0) :
    Guarantees P U p F G := by
  have left := h.experiment 1000 hp mf df
  have rr := h.experiment 1000 hp mg.neg dg.neg
  have eq : spread P U (category p) (-E) = spread P U (category p) E :=
    congrArg Real.toNNReal (variance_neg (μ := P) (X := fun ω => E (category p (U 0 ω))))
  rw [eq] at rr
  have right : BootstrapLaw (repeated P 1000) (gaussianReal 0 (spread P U (category p) E))
      root (-(G p)) (-(fun n z => fitted U p G n z.1)) (-(samples 1000 U p G)) := rr
  have pos : ∀ᶠ n in atTop, 0 < root n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold root
    positivity
  have := nullSingletonClass_gaussianReal (μ := 0) vf
  have := nullSingletonClass_gaussianReal (μ := 0) vg
  exact ⟨chapterCoverage left right pos pos,outwardCoverage left right pos pos⟩

variable [Nonempty I] [Fintype J] [DecidableEq J]
    {x : I → J} {a y : I → ℝ} {L : ℝ}

/-- Chapter 5, finite outcomes, saturated propensity and quantile fits,
positive overlap and, for L > 1, strict CDF crossings for both signs. -/
theorem regularCoverage (h : UniformSeeds P U) (hp : Weights p)
    (ty : Regular x a y L p) (cy : Regular x (1-a) y L p)
    (tn : Regular x a (-y) L p) (cn : Regular x (1-a) (-y) L p)
    (vl : spread P U (category p) (fderiv ℝ (endpoint x a (-y) L) p) ≠ 0)
    (vu : spread P U (category p) (fderiv ℝ (endpoint x a y L) p) ≠ 0) :
    Guarantees P U p (-(endpoint x a (-y) L)) (endpoint x a y L) := by
  have cy' : Regular x (1-a) (-(-y)) L p := by rwa [neg_neg]
  apply smoothCoverage h hp (endpointMeas _ _ _ _).neg (endpointMeas _ _ _ _)
    (endpointDerivative tn cy').neg (endpointDerivative ty cn) _ vu
  let D := fderiv ℝ (endpoint x a (-y) L) p
  have eq : spread P U (category p) (-D) = spread P U (category p) D :=
    congrArg Real.toNNReal (variance_neg (μ := P) (X := fun ω => D (category p (U 0 ω))))
  exact ne_of_eq_of_ne eq vl

/-- At sensitivity one the bounds coincide, including in each resample.
No assumption on the outcome quantiles is required. -/
theorem pointOneLimit (h : UniformSeeds P U) (hp : Weights p)
    (binary : ∀ i, a i = 0 ∨ a i = 1)
    (overlap : ∀ u, 0 < total (selected x a u) p ∧
      total (selected x a u) p < total (group x u) p)
    (v : spread P U (category p) (fderiv ℝ (endpoint x a y 1) p) ≠ 0) :
    let F := endpoint x a y 1
    let μ := gaussianReal 0 (spread P U (category p) (fderiv ℝ F p))
    let A := samples 1000 U p (-(endpoint x a (-y) 1))
    let C := samples 1000 U p F
    let prob := coverage (repeated P 1000) (-(endpoint x a (-y) 1) p) (F p)
    Tendsto (fun n => prob (fun ω => type7 (1/40) (A n ω))
      (fun ω => type7 (39/40) (C n ω))) atTop (𝓝 (1-2*miss μ (24 : Fin 1000) 25 (39/40))) ∧
    Tendsto (fun n => prob (fun ω => order 24 (A n ω))
      (fun ω => order 975 (C n ω))) atTop (𝓝 (951/1001)) := by
  have hc (u) : total (selected x (1-a) u) p = total (group x u) p - total (selected x a u) p := by
    simp only [total,selected,Pi.sub_apply,Pi.one_apply,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have t : Regular x a y 1 p := ⟨le_rfl,binary,overlap,.inl rfl⟩
  have c : Regular x (1-a) (-y) 1 p := by
    refine ⟨le_rfl,?_,?_,.inl rfl⟩
    · intro i
      rcases binary i with ha|ha <;> simp [ha]
    · intro u
      rw [hc]
      exact ⟨sub_pos.mpr (overlap u).2,sub_lt_self _ (overlap u).1⟩
  let F := endpoint x a y 1
  let D := fderiv ℝ F p
  let μ := gaussianReal 0 (spread P U (category p) D)
  have mf : Measurable F := endpointMeas _ _ _ _
  have df := endpointDerivative t c
  have left := h.experiment 1000 hp mf df
  have right : BootstrapLaw (repeated P 1000) μ root (-(F p))
      (-(fun n z => fitted U p F n z.1)) (-(samples 1000 U p F)) := by
    have rr := h.experiment 1000 hp mf.neg df.neg
    have eq : spread P U (category p) (-D) = spread P U (category p) D :=
      congrArg Real.toNNReal (variance_neg (μ := P) (X := fun ω => D (category p (U 0 ω))))
    rw [eq] at rr
    exact rr
  have pos : ∀ᶠ n in atTop, 0 < root n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold root
    positivity
  have meas (n) : Measurable (samples 1000 U p F n) := by
    apply Measurable.of_eval
    intro i
    have m : Measurable (fun z : Ω × (Fin 1000 → Ω) => table U p n z.1) :=
      (h.tableMeas p n).comp measurable_fst
    have ev : Measurable (fun z : Ω × (Fin 1000 → Ω) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact mf.comp ((Finset.measurable_fun_sum (Finset.range n) fun j _ =>
      categoryMeas m ((h.meas j).comp ev)).const_smul (n:ℝ)⁻¹)
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal v
  have eq : -(endpoint x a (-y) 1 p) = F p := congrFun (pointOne x a y) p
  dsimp only
  rw [pointOne,eq]
  constructor
  · rw [two_mul]
    exact chapterPoint left right pos pos meas
  · have law := pointLimit left right pos pos meas (i := 24) (j := 24) (r := 0) le_rfl
      ⟨le_rfl,zero_le_one⟩ (by decide)
    have m : miss μ (24:Fin 1000) 24 0 = 25/1001 := by
      have prob := rankProbability μ (24:Fin 1000)
      norm_num at prob
      simpa [miss,blend] using prob
    rw [m] at law
    norm_num [blend] at law
    exact law

end
end CausalEconometrics.Bootstrap
