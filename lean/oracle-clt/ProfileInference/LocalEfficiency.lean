import ProfileInference.LocalRegular

/-! Attainment of the asymptotic variance bound in Chapter 8. Compare
the limiting distribution with all finite-variance regular limits.
The ATT result alone requires overlap only on the control side. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
open Influence

structure Efficient (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Z)
    (U : ℕ → Ω → Z) (T : (Z → ℝ) → ℝ) (D : ℕ → Ω → ℝ) (v : ℝ) : Prop where
  regular : Regular P μ U T D (gaussianReal 0 v.toNNReal)
  finite : MemLp id 2 (gaussianReal 0 v.toNNReal)
  attained : Var[id; gaussianReal 0 v.toNNReal] = v
  minimal : ∀ (B : ℕ → Ω → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L],
    Regular P μ U T B L → MemLp id 2 L → v ≤ Var[id; L]

theorem efficientOfExpansion {T : (Z → ℝ) → ℝ} {D : ℕ → Ω → ℝ}
    {F : ℕ → ℕ → Ω → ℝ} {θ : ℝ} (a : Sample P μ U) (grad : Gradient μ T f)
    (baseValue : T (fun _ => 1) = θ) (e : Expansion P μ U f D F θ) :
    Efficient P μ U T D (Var[f; μ]) := by
  refine ⟨regularOfLinear a grad e.mt ?_,?_,?_,?_⟩
  · rw [baseValue]; exact e.linear
  · simpa using (memLp_id_gaussianReal (μ := 0) (v := (Var[f; μ]).toNNReal) 2)
  · rw [variance_id_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
  intro B L _ r i
  exact grad.lowerBound a (r _ grad.toScore) i

variable {X K : Type*} [MeasurableSpace X] {δ : ℝ} {H : Population X μ δ}
  [DecidableEq K] [Fintype K] {split : ℕ → ℕ → K} {J : Treated H}
  {L L₀ : ∀ k, Learner H split k} {L₁ : ∀ k, Learner J.reverse split k}

theorem attEfficient (a : Sample P μ U) (pos : 0 < H.fraction) (r : Accurate P U L) :
    Efficient P μ U (att H) (estimate (fun i => H.a ∘ U i) (fitted L U))
      (Var[H.attIF; μ]) :=
  efficientOfExpansion a (attGradient H pos) (attBase H) (r.ratio a pos)

theorem ateEfficient (a : Sample P μ U) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁) :
    Efficient P μ U (ate J) (avg (armDifference J L₀ L₁ U)) (Var[J.ateIF; μ]) :=
  efficientOfExpansion a (ateGradient J) (ateBase J) (J.armExpansion a r₀ r₁)

theorem contrastEfficient (a : Sample P μ U) (pos : 0 < H.fraction)
    (r : Accurate P U L) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁) (b c : ℝ) :
    let A := fun i => H.a ∘ U i
    let F := fitted L U
    let B := armDifference J L₀ L₁ U
    Efficient P μ U (fun w => b*att H w + c*ate J w)
      (fun n ω => b*estimate A F n ω + c*avg B n ω)
      (Var[fun z => b*H.attIF z + c*J.ateIF z; μ]) := by
  intro A F B
  exact efficientOfExpansion a ((attGradient H pos).combine (ateGradient J) b c)
    (by rw [attBase,ateBase]) ((r.ratio a pos).combine a.meas (J.armExpansion a r₀ r₁) b c)

end
end CausalEconometrics.Efficiency
