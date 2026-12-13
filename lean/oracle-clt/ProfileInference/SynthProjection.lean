import ProfileInference.SynthAxis

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

abbrev Panel (I T : Type) := I → T → ℝ

variable {I T : Type} [Fintype I] [Fintype T] (U : Axis I) (V : Axis T)

def cross (X Y : Panel I T) := ∑ i, ∑ t, U.w i * V.w t * X i t * Y i t
def ss (X : Panel I T) := cross U V X X

def addFit (fe : Bool) (a : I → ℝ) (b : T → ℝ) (i : I) (t : T) :=
  (if fe then a i else 0) + b t

structure Balanced (fe : Bool) (E : Panel I T) : Prop where
  col : ∀ t, ∑ i, U.w i * E i t = 0
  row : fe = true → ∀ i, ∑ t, V.w t * E i t = 0

variable {U V} {fe : Bool} {E : Panel I T}

theorem Balanced.orth (h : Balanced U V fe E) (a : I → ℝ) (b : T → ℝ) :
    cross U V E (addFit fe a b) = 0 := by
  have e (i : I) (t : T) :
      U.w i * V.w t * E i t * addFit fe a b i t =
      U.w i * (if fe then a i else 0) * (V.w t * E i t) +
      V.w t * b t * (U.w i * E i t) := by unfold addFit; ring
  unfold cross
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f := fun i t => V.w t * b t * (U.w i * E i t))]
  simp only [← mul_sum,h.col,mul_zero,sum_const_zero,add_zero]
  cases fe
  · simp
  · simp [h.row rfl]

theorem Balanced.excess (h : Balanced U V fe E) (a : I → ℝ) (b : T → ℝ) :
    ss U V (fun i t => E i t + addFit fe a b i t) =
    ss U V E + ss U V (addFit fe a b) := by
  have e (i : I) (t : T) :
      U.w i * V.w t * (E i t + addFit fe a b i t) * (E i t + addFit fe a b i t) =
      U.w i * V.w t * E i t * E i t +
      U.w i * V.w t * addFit fe a b i t * addFit fe a b i t +
      2 * (U.w i * V.w t * E i t * addFit fe a b i t) := by ring
  have z := h.orth a b
  unfold cross at z
  simp only [ss,cross,e,sum_add_distrib,← mul_sum,z,mul_zero,add_zero]

variable (U V)
theorem nonneg (X : Panel I T) : 0 ≤ ss U V X :=
  sum_nonneg fun i _ => sum_nonneg fun t _ => by
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (U.nn i) (V.nn t)) (mul_self_nonneg _)

def date (Y : Panel I T) (t : T) := U.avg fun i => Y i t
def unit (Y : Panel I T) (i : I) := V.avg fun t => Y i t - date U Y t
def resid (fe : Bool) (Y : Panel I T) (i : I) (t : T) :=
  Y i t - addFit fe (unit U V Y) (date U Y) i t

theorem centeredUnit (Y : Panel I T) : ∑ i, U.w i * unit U V Y i = 0 := by
  simp only [unit,Axis.avg,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  have z (t : T) : ∑ i, U.w i * (V.w t * (Y i t - date U Y t)) = 0 := by
    simp_rw [mul_left_comm (U.w _) (V.w t),← mul_sum]
    rw [date,U.center,mul_zero]
  simp [z]

theorem balanced (fe : Bool) (Y : Panel I T) : Balanced U V fe (resid U V fe Y) where
  col t := by
    have e (i : I) : resid U V fe Y i t =
        Y i t - date U Y t - (if fe then unit U V Y i else 0) := by
      unfold resid addFit
      ring
    have z : ∑ i, U.w i * (Y i t - date U Y t) = 0 := U.center _
    simp only [e,mul_sub (U.w _) (_ - _),sum_sub_distrib,z]
    cases fe <;> simp [centeredUnit]
  row h i := by
    have e (t : T) : resid U V fe Y i t = (Y i t - date U Y t) - unit U V Y i := by
      simp [resid,addFit,h]; ring
    simp_rw [e]
    exact V.center _

end
end CausalEconometrics.Synthetic
