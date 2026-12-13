import ProfileInference.SynthObjective

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

variable {I T : Type} [Fintype I] [Fintype T] (U : Axis I) (V : Axis T)

def gap (Y : Panel I T) (t : T) := ∑ i, U.signed true i * Y i t
def after (Y : Panel I T) := ∑ t, (V.w t * V.g t / V.one) * gap U Y t
def before (Y : Panel I T) := ∑ t, (V.w t * (1 - V.g t) / V.zero) * gap U Y t

theorem weightedGap (fe : Bool) (Y : Panel I T) :
    contrast U V fe Y = ∑ t, V.signed fe t * gap U Y t := by
  simp only [contrast,gap,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Equation 17 keeps the time effects alone. Equal date weights give the
simple post average. Pre dates can still enter estimation of donor weights. -/
theorem syntheticControl (Y : Panel I T) (τ : ℝ) :
    Minimizes U V false Y τ ↔ τ = after U V Y := by
  rw [unique,weightedGap]
  simp [after,Axis.signed]

/-- Equation 18 and, with unit weights everywhere, Equation 16. -/
theorem syntheticDiD (Y : Panel I T) (τ : ℝ) :
    Minimizes U V true Y τ ↔ τ = after U V Y - before U V Y := by
  rw [unique,weightedGap]
  simp [after,before,Axis.signed,sub_mul,sum_sub_distrib]

theorem unweighted (hu : ∀ i, U.w i = 1) (hv : ∀ t, V.w t = 1)
    (Y : Panel I T) (τ μ : ℝ) (a : I → ℝ) (b : T → ℝ) :
    loss U V true Y τ μ a b =
      ∑ i, ∑ t, (Y i t - μ - a i - b t - block U V i t * τ)^2 := by
  simp [loss,hu,hv]

theorem noUnit (hv : ∀ t, V.w t = 1)
    (Y : Panel I T) (τ μ : ℝ) (a : I → ℝ) (b : T → ℝ) :
    loss U V false Y τ μ a b =
      ∑ i, ∑ t, U.w i * (Y i t - μ - b t - block U V i t * τ)^2 := by
  simp [loss,hv]

/-- A level shift in the treated group passes into SC one for one.
It vanishes from DiD and SDiD. Hold the first-stage weights fixed. -/
theorem levelShift (fe : Bool) (Y : Panel I T) (c : ℝ) :
    contrast U V fe (fun i t => Y i t + c * U.g i) =
    contrast U V fe Y + if fe then 0 else c := by
  have e (t : T) : gap U (fun i t => Y i t + c * U.g i) t = gap U Y t + c := by
    simp only [gap,mul_add,sum_add_distrib,mul_left_comm (U.signed true _) c,← mul_sum,
      U.signedGroup,mul_one]
  have sumAfter : ∑ t, V.signed false t = 1 := by
    simp only [Axis.signed,Bool.false_eq_true,ite_false,sub_zero,← sum_div]
    exact div_self V.high.ne'
  rw [weightedGap,weightedGap]
  simp only [e,mul_add,sum_add_distrib,← sum_mul]
  cases fe <;> simp [V.sumSigned,sumAfter]

/-- Multiplying all weights within either arm by a positive constant
preserves the signed contrast if the conditional weights agree. -/
theorem sameConditional (A : Axis I) (B : Axis T) (fe : Bool) (Y : Panel I T)
    (hu : ∀ i, U.signed true i = A.signed true i)
    (ht : ∀ t, V.signed fe t = B.signed fe t) (τ : ℝ) :
    Minimizes U V fe Y τ ↔ Minimizes A B fe Y τ := by
  simp only [unique,contrast,hu,ht]

end
end CausalEconometrics.Synthetic
