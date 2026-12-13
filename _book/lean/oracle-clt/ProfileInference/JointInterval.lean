import ProfileInference.JointCovariance

/-! Chapter 8, paired-att-ate. Distinct fits for the ATT and ATE are
permitted, even for their two control regressions. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
open Population
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {H : Population X μ δ}
variable [DecidableEq K] {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}
open CrossFit
open Influence
variable [Fintype K] {J : Treated H} {L L₀ : ∀ k, Learner H split k}
  {L₁ : ∀ k, Learner J.reverse split k}

/-- Joint normal approximation in terms of all fixed projections.
The estimated cross moment converges to the covariance for one subject. -/
theorem jointATTATE (s : Sample P μ U) (pos : 0 < H.fraction)
    (r : Accurate P U L) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁) :
    let A := fun i => H.a ∘ U i
    let F := fitted L U
    let B := armDifference J L₀ L₁ U
    let V := influence A F
    let W := demean B
    TendstoInMeasure P (fun n t => scoreCov n (fun i => V n i t) (fun i => W n i t))
      atTop (fun _ => cov[H.attIF,J.ateIF; μ]) ∧
    ∀ a b : ℝ, let v := Var[fun z => a*H.attIF z + b*J.ateIF z; μ]
               TendstoInMeasure P (fun n t => scoreSpread n
                 (fun i => a*V n i t + b*W n i t)) atTop (fun _ => v) ∧
               TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n *
                 ((a*estimate A F n t + b*avg B n t) - (a*H.target + b*J.ate)))
                 atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) := by
  intro A F B V W
  have h := r.ratio s pos
  have g := J.armExpansion s r₀ r₁
  exact ⟨h.covLimit s g,fun a b => (h.combine s.meas g a b).limit s⟩

/-- Wald interval for the paired gap. Positivity concerns the variance
of the difference. Marginal positive variances would be insufficient. -/
theorem pairedATTATE (s : Sample P μ U) (pos : 0 < H.fraction)
    (r : Accurate P U L) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁)
    (positive : 0 < Var[H.attIF; μ] - 2*cov[H.attIF,J.ateIF; μ] + Var[J.ateIF; μ])
    (z : ℝ) (hz : 0 ≤ z) :
    let A := fun i => H.a ∘ U i
    let F := fitted L U
    let B := armDifference J L₀ L₁ U
    let v := Var[H.attIF; μ] - 2*cov[H.attIF,J.ateIF; μ] + Var[J.ateIF; μ]
    WaldLimits P (fun n t => estimate A F n t - avg B n t)
      (fun n t => scoreSE n (fun i => influence A F n i t - demean B n i t))
      (H.target - J.ate) (Real.sqrt v) z := by
  intro A F B v
  have h := r.ratio s pos
  have g := J.armExpansion s r₀ r₁
  have sp : 0 < Real.sqrt v := Real.sqrt_pos.mpr positive
  let σ : NNReal := ⟨Real.sqrt v,sp.le⟩
  have eq : Var[fun z => H.attIF z - J.ateIF z; μ] = (σ:ℝ)^2 :=
    (variance_fun_sub h.moment g.moment).trans (Real.sq_sqrt positive.le).symm
  exact (h.difference s g).wald s σ sp eq z hz

end
end CausalEconometrics.ATT
