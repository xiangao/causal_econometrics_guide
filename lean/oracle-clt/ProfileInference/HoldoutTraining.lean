import ProfileInference.HoldoutZero
import ProfileInference.HoldoutInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

def event (a b : T → ℕ → Ω → ℝ) (θ : T → ℝ) (z : ℝ) (n : ℕ) :=
  {u : T × Ω | covers (a u.1 n u.2) (b u.1 n u.2) (θ u.1) z}

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
theorem measurableEvent {a b : T → ℕ → Ω → ℝ} {θ : T → ℝ} (z : ℝ) (n : ℕ)
    (ma : Measurable fun u : T × Ω => a u.1 n u.2)
    (mb : Measurable fun u : T × Ω => b u.1 n u.2) (mt : Measurable θ) :
    MeasurableSet (event a b θ z n) := by
  have m := measurable_const (a := z) |>.mul mb
  exact (measurableSet_le (ma.sub m) (mt.comp measurable_fst)).inter
    (measurableSet_le (mt.comp measurable_fst) (ma.add m))

theorem integrateCoverage {D : ℕ → Set (T × Ω)} {L : T → ENNReal}
    (m : ∀ n, MeasurableSet (D n))
    (cond : ∀ᵐ t ∂Q, Tendsto (fun n => P (Prod.mk t ⁻¹' D n)) atTop (𝓝 (L t))) :
    Tendsto (fun n => (Q.prod P) (D n)) atTop (𝓝 (∫⁻ t, L t ∂Q)) := by
  simp_rw [fun n => Measure.prod_apply (μ := Q) (ν := P) (m n)]
  exact tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_measure_prodMk_left (m n))
    (fun _ => Eventually.of_forall fun _ => prob_le_one) (by simp) cond

/-- Keep the training law fixed. The target varies with the training
draw, and only the independent evaluation sample grows. -/
theorem averageWald {a b : T → ℕ → Ω → ℝ} {θ : T → ℝ} {z : ℝ}
    (m : ∀ n, MeasurableSet (event a b θ z n))
    (h : ∀ᵐ t ∂Q, ∃ σ, WaldLimits P (a t) (b t) (θ t) σ z) :
    Tendsto (fun n => (Q.prod P) (event a b θ z n)) atTop (𝓝 (level z)) := by
  have e : (∫⁻ _ : T, level z ∂Q) = level z := by simp
  rw [← e]
  apply integrateCoverage m
  filter_upwards [h] with t ht
  obtain ⟨_,w⟩ := ht
  exact w.2.2

variable (A B : T → Rule X) (E : T → Evaluation μ x) (c : ℝ)

def policyEvent (U : ℕ → Ω → Z) (z : ℝ) :=
  event (fun t => mean U (gain (A t) (B t) (E t) c))
    (fun t => se U (gain (A t) (B t) (E t) c))
    (fun t => value (A t) (B t) (E t) c) z

omit [IsProbabilityMeasure P] in
theorem measurablePolicy (s : Sample P μ U)
    (joint : Measurable (fun u : T × Z => gain (A u.1) (B u.1) (E u.1) c u.2)) (z : ℝ) (n : ℕ) :
    MeasurableSet (policyEvent A B E c U z n) := by
  have m (i) : Measurable fun u : T × Ω => gain (A u.1) (B u.1) (E u.1) c (U i u.2) :=
    joint.comp (measurable_fst.prodMk ((s.meas i).comp measurable_snd))
  apply measurableEvent
  · unfold mean scoreMean
    fun_prop
  · unfold se scoreSE scoreSpread scoreMean
    fun_prop
  simp_rw [← gainMean]
  exact joint.stronglyMeasurable.integral_prod_right'.measurable

theorem trainedPolicies (s : Sample P μ U)
    (joint : Measurable (fun u : T × Z => gain (A u.1) (B u.1) (E u.1) c u.2))
    (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n => (Q.prod P) (policyEvent A B E c U z n)) atTop
      (𝓝 (∫⁻ t, if Var[gain (A t) (B t) (E t) c; μ] = 0 then 1 else level z ∂Q)) := by
  apply integrateCoverage (measurablePolicy A B E c s joint z)
  filter_upwards with t
  have h := conditionalCoverage s _ (gainMeas (A t) (B t) (E t) c)
    (gainLp (A t) (B t) (E t) c) z hz
  rw [gainMean] at h
  exact h

end
end CausalEconometrics.Holdout
