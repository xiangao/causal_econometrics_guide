import ProfileInference.LMTPRate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

open Gates

structure Arm (Z Ω : Type*) where
  truth : Z → Truth
  fit : ℕ → ℕ → Ω → Fit

variable {Z Ω : Type*} {U : ℕ → Ω → Z}

namespace Arm
variable (A : Arm Z Ω)

def prediction : Rows Ω := fun n i t => (A.fit n i t).reported
def validation : Rows Ω := fun n i t => (A.fit n i t).row
def targeting : Rows Ω := fun n i t => (A.fit n i t).targeting
def gap : Rows Ω := fun n i t => (A.fit n i t).gap
def delta (U : ℕ → Ω → Z) (f : Fit → Truth → ℝ) : Rows Ω :=
  fun n i t => f (A.fit n i t) (A.truth (U i t))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Empirical conditions for the two fitted regressions. Only a
mean-square condition is imposed on the validation correction gap. -/
structure Accurate (P : Measure Ω) (U : ℕ → Ω → Z) : Prop where
  pred : ∀ n i, Measurable (A.prediction n i)
  val : ∀ n i, Measurable (A.validation n i)
  mt : ∀ n i, Measurable (A.targeting n i)
  transfer : Small P (fun n i t => (A.fit n i t).transfer)
  balance : Small P (A.delta U Fit.balance)
  noise : Small P (A.delta U Fit.noise)
  first : ProductRate P (A.delta U Fit.dw) (A.delta U Fit.dx)
  path : ProductRate P (A.delta U Fit.dp) (A.delta U Fit.dy)
  solved : TendstoInMeasure P (scale A.targeting) atTop 0
  stable : MSE P A.gap

variable {A}

theorem Accurate.combined (h : A.Accurate P U) :
    Small P (A.delta U Fit.error) := by
  have eq : A.delta U Fit.error =
      fun n i t => (A.fit n i t).transfer + A.delta U Fit.balance n i t +
        A.delta U Fit.noise n i t + A.delta U Fit.dw n i t * A.delta U Fit.dx n i t +
        A.delta U Fit.dp n i t * A.delta U Fit.dy n i t := by
    funext n i t
    exact Fit.split _ _
  rw [eq]
  exact (((h.transfer.add h.balance).add h.noise).add h.first.small).add h.path.small

omit [IsProbabilityMeasure P] in
theorem Accurate.gapMeas (h : A.Accurate P U) (n i : ℕ) : Measurable (A.gap n i) := by
  have e : A.gap n i = fun t => A.validation n i t - A.prediction n i t - A.targeting n i t := by
    funext t
    simp only [gap,validation,prediction,targeting,Fit.gap,Fit.row,Fit.reported,score]
    ring
  rw [e]
  exact ((h.val n i).sub (h.pred n i)).sub (h.mt n i)

theorem Accurate.rowError (h : A.Accurate P U) :
    MSE P (fun n i t => A.validation n i t - (A.truth (U i t)).row) := by
  have h₁ := h.combined
  have h₂ := msePair (show MSE P _ from h₁.second) h.stable 1 1 (fun n i =>
    ((h₁.meas n i).const_mul _).add ((h.gapMeas n i).const_mul _))
  have e : (fun n i t => A.validation n i t - (A.truth (U i t)).row) =
      fun n i t => A.delta U Fit.error n i t + A.gap n i t := by
    funext n i t
    exact Fit.validation _ _
  rw [e]
  simpa only [one_mul] using h₂

theorem Accurate.predError (h : A.Accurate P U) :
    smallMean P (fun i t => (A.truth (U i t)).row) A.prediction := by
  have h₁ := h.combined
  have e : (fun n i t => A.prediction n i t - (A.truth (U i t)).row) =
      fun n i t => A.delta U Fit.error n i t - A.targeting n i t := by
    funext n i t
    exact Fit.plugin _ _
  change TendstoInMeasure P (scale (fun n i t =>
    A.prediction n i t - (A.truth (U i t)).row)) atTop 0
  rw [e]
  have me := h₁.meas
  have mt := h.mt
  apply pairLimit h₁.first h.solved (fun n => by unfold scale avg scoreMean; fun_prop)
  filter_upwards with t
  intro k _ x y
  have lim := x.sub y
  rw [sub_zero] at lim
  apply lim.congr
  intro j
  simp only [scale,avg,scoreMean,Finset.sum_sub_distrib,sub_div,mul_sub]

end Arm

end
end CausalEconometrics.LMTP
