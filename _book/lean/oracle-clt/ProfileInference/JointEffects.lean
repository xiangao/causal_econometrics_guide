import ProfileInference.JointArms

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
variable [Fintype K]

def Accurate (P : Measure Ω) (U : ℕ → Ω → Z) (L : ∀ k, Learner H split k) :=
  ∀ k, PredictionRates P ((L k).propError U) ((L k).meanError U)

theorem Accurate.errors {L : ∀ k, Learner H split k} (r : Accurate P U L) (s : Sample P μ U) :
    smallMean P (fun i => H.oracle ∘ U i) (fitted L U) ∧
    smallSquare P (fun i => H.oracle ∘ U i) (fitted L U) := by
  have val (k) : Validation P P P (masked (fun n i _ => split n i)
      (fun i => H.oracle ∘ U i) (fitted L U) k) := by
    rw [maskedChange]
    exact (L k).validation s (r k)
  exact foldRates val (fun i => H.measurableOracle.comp (s.meas i)) (measurableFitted L s)

def Population.attIF (H : Population X μ δ) (z : Z) := H.score z / H.fraction

def Treated.ateIF (J : Treated H) (z : Z) := H.oracle z - J.reverse.oracle z - J.ate

theorem Accurate.ratio {L : ∀ k, Learner H split k} (r : Accurate P U L)
    (s : Sample P μ U) (pos : 0 < H.fraction) :
    Expansion P μ U H.attIF (estimate (fun i => H.a ∘ U i) (fitted L U))
      (influence (fun i => H.a ∘ U i) (fitted L U)) H.target := by
  obtain ⟨rate,mse⟩ := r.errors s
  have h := H.study s pos
  have mf := measurableFitted L s
  have ma := h.ma
  refine ⟨H.measurableScore.div_const _,?_,?_,?_,?_,h.linearize mf rate,
    h.normalizedRows mf rate mse⟩
  · intro n
    unfold estimate share scoreMean
    fun_prop
  · intro n i
    unfold influence residual estimate share scoreMean
    fun_prop
  · unfold Population.attIF
    simp only [div_eq_mul_inv]
    exact H.scoreMoment.mul_const _
  · unfold Population.attIF
    rw [integral_div,H.centeredMean pos,zero_div]

theorem Accurate.mean {L : ∀ k, Learner H split k} (r : Accurate P U L) (s : Sample P μ U) :
    Expansion P μ U (fun z => H.oracle z - ∫ v, H.oracle v ∂μ)
      (avg (fitted L U)) (demean (fitted L U)) (∫ z, H.oracle z ∂μ) := by
  obtain ⟨rate,mse⟩ := r.errors s
  exact meanExpansion s H.measurableOracle H.oracleMoment rfl (measurableFitted L s) rate mse

theorem Treated.armExpansion (J : Treated H)
    {L₀ : ∀ k, Learner H split k} {L₁ : ∀ k, Learner J.reverse split k}
    (s : Sample P μ U) (r₀ : Accurate P U L₀) (r₁ : Accurate P U L₁) :
    let B := armDifference J L₀ L₁ U
    Expansion P μ U J.ateIF (avg B) (demean B) J.ate := by
  intro B
  have h := (r₀.mean s).combine s.meas (r₁.mean s) 1 (-1)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg,J.ateIdentity] at h
  have eq : J.ateIF = fun z =>
      (H.oracle z - ∫ v, H.oracle v ∂μ) - (J.reverse.oracle z - ∫ v, J.reverse.oracle v ∂μ) := by
    funext z
    rw [ateIF,← J.ateIdentity]
    ring
  have avgEq : avg B = fun n t => avg (fitted L₀ U) n t - avg (fitted L₁ U) n t := by
    funext n t
    simp only [B,armDifference,avg,scoreMean,Finset.sum_sub_distrib,sub_div]
  have rowEq : demean B = fun n i t =>
      demean (fitted L₀ U) n i t - demean (fitted L₁ U) n i t := by
    funext n i t
    unfold demean
    rw [avgEq]
    dsimp [B,armDifference]
    ring
  rw [eq,avgEq,rowEq]
  exact h

end
end CausalEconometrics.ATT
