import ProfileInference.PathVersion
import ProfileInference.PathEffects
import ProfileInference.JointInterval

/-! The same gradient gives a sharp information ratio, the limiting
variance of each cross-fitted linear contrast and the probability limit
of its estimated influence variance. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT Influence
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {f g : Z → ℝ} {T V : (Z → ℝ) → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Gradient.scale (h : Gradient μ T f) (a : ℝ) :
    Gradient μ (fun w => a*T w) (fun z => a*f z) := by
  refine ⟨⟨(testConst a).mul h.toTest,?_⟩,fun s hs => ?_⟩
  · rw [integral_const_mul,h.center,mul_zero]
  simp_rw [mul_left_comm _ a,integral_const_mul]
  exact (h.derivative s hs).const_mul a

theorem Gradient.combine (h : Gradient μ T f) (k : Gradient μ V g) (a b : ℝ) :
    Gradient μ (fun w => a*T w+b*V w) (fun z => a*f z+b*g z) := by
  simpa only [neg_mul,sub_neg_eq_add] using (h.scale a).sub (k.scale (-b))

variable {X : Type*} [MeasurableSpace X] {δ : ℝ} {H : Population X μ δ}

theorem informationBound (J : Treated H) (pos : 0 < H.fraction) (a b : ℝ)
    (var : 0 < Var[fun z => a*H.attIF z + b*J.ateIF z; μ]) :
    IsGreatest (ratios μ (fun w => a*att H w + b*ate J w))
      (Var[fun z => a*H.attIF z + b*J.ateIF z; μ]) :=
  ((attGradient H pos).combine (ateGradient J) a b).sharp var

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [DecidableEq K] [Fintype K] {split : ℕ → ℕ → K} {U : ℕ → Ω → Z}
  {J : Treated H} {L L₀ : ∀ k, Learner H split k} {L₁ : ∀ k, Learner J.reverse split k}

theorem crossFitInformation (s : Sample P μ U) (pos : 0 < H.fraction)
    (r : Accurate P U L) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁)
    (a b : ℝ) (positive : 0 < Var[fun z => a*H.attIF z + b*J.ateIF z; μ]) :
    let A := fun i => H.a ∘ U i
    let F := fitted L U
    let B := armDifference J L₀ L₁ U
    let v := Var[fun z => a*H.attIF z + b*J.ateIF z; μ]
    IsGreatest (ratios μ (fun w => a*att H w + b*ate J w)) v ∧
    TendstoInMeasure P (fun n t => scoreSpread n
      (fun i => a*influence A F n i t + b*demean B n i t)) atTop (fun _ => v) ∧
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n *
      ((a*estimate A F n t + b*avg B n t) - (a*H.target+b*J.ate)))
      atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) :=
  ⟨informationBound J pos a b positive, (jointATTATE s pos r r₀ r₁).2 a b⟩

end
end CausalEconometrics.Efficiency
