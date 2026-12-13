import ProfileInference.SynthProjection

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

variable {I T : Type} [Fintype I] [Fintype T] (U : Axis I) (V : Axis T)

def block (i : I) (t : T) := U.g i * V.g t
def reg (fe : Bool) (i : I) (t : T) := U.residual true i * V.residual fe t
def curvature (fe : Bool) := U.factor true * V.factor fe
def contrast (fe : Bool) (Y : Panel I T) :=
  ∑ i, U.signed true i * ∑ t, V.signed fe t * Y i t

theorem blockSplit (fe : Bool) (i : I) (t : T) :
    block U V i t = reg U V fe i t +
    addFit fe (fun j => U.residual true j * V.offset fe)
      (fun s => U.offset true * V.g s) i t := by
  cases fe <;> simp [block,reg,addFit,Axis.residual,Axis.offset] <;> ring

theorem regBalanced (fe : Bool) : Balanced U V fe (reg U V fe) where
  col t := by simp only [reg,← mul_assoc,← sum_mul,U.centered,zero_mul]
  row h i := by
    subst fe
    simp only [reg,mul_left_comm (V.w _) (U.residual true i),← mul_sum,V.centered,mul_zero]

theorem curvaturePos (fe : Bool) : 0 < curvature U V fe :=
  mul_pos (U.factorPos _) (V.factorPos _)

theorem score (fe : Bool) (Y : Panel I T) :
    cross U V (reg U V fe) Y = curvature U V fe * contrast U V fe Y := by
  simp only [cross,curvature,contrast,reg,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  rw [show U.w i * V.w t * (U.residual true i * V.residual fe t) =
    U.w i * U.residual true i * (V.w t * V.residual fe t) by ring,U.weight,V.weight]
  ring

theorem regNorm (fe : Bool) : ss U V (reg U V fe) = curvature U V fe := by
  unfold ss cross curvature
  rw [← U.norm,← V.norm,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold reg; ring

theorem scoreResidual (fe : Bool) (Y : Panel I T) :
    cross U V (reg U V fe) (resid U V fe Y) =
      curvature U V fe * contrast U V fe Y := by
  rw [← score]
  have z := (regBalanced U V fe).orth (unit U V Y) (date U Y)
  unfold cross at z ⊢
  simp only [resid,mul_sub,sum_sub_distrib,z,sub_zero]

def error (fe : Bool) (Y : Panel I T) (τ : ℝ) (i : I) (t : T) :=
  resid U V fe Y i t - τ * reg U V fe i t

theorem errorBalanced (fe : Bool) (Y : Panel I T) (τ : ℝ) :
    Balanced U V fe (error U V fe Y τ) where
  col t := by
    simp only [error,mul_sub,mul_left_comm (U.w _) τ,sum_sub_distrib,← mul_sum,
      (balanced U V fe Y).col,(regBalanced U V fe).col,mul_zero,sub_zero]
  row h i := by
    simp only [error,mul_sub,mul_left_comm (V.w _) τ,sum_sub_distrib,← mul_sum,
      (balanced U V fe Y).row h,(regBalanced U V fe).row h,mul_zero,sub_zero]

end
end CausalEconometrics.Synthetic
