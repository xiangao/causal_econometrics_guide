import OracleCLT

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

/-- One margin of a rectangular panel. g indicates treated units or post dates.
Weights can vanish. The total in each group must be positive. -/
structure Axis (I : Type) [Fintype I] where
  w : I → ℝ
  g : I → ℝ
  nn : ∀ i, 0 ≤ w i
  binary : ∀ i, g i * g i = g i
  high : 0 < ∑ i, w i * g i
  low : 0 < ∑ i, w i * (1 - g i)

namespace Axis
variable {I : Type} [Fintype I] (U : Axis I)

def one := ∑ i, U.w i * U.g i
def zero := ∑ i, U.w i * (1 - U.g i)
def mass := ∑ i, U.w i
def avg (x : I → ℝ) := (∑ i, U.w i * x i) / U.mass

theorem total : U.mass = U.one + U.zero := by
  unfold mass one zero
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem positive : 0 < U.mass := by rw [U.total]; exact add_pos U.high U.low

theorem center (x : I → ℝ) : ∑ i, U.w i * (x i - U.avg x) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,avg]
  rw [show ∑ i, U.w i = U.mass from rfl,mul_div_cancel₀ _ U.positive.ne',sub_self]

/-- If the corresponding nuisance effect is absent, retain the raw indicator. -/
def offset (fe : Bool) := if fe then U.avg U.g else 0
def residual (fe : Bool) (i : I) := U.g i - U.offset fe
def factor (fe : Bool) := if fe then U.one * U.zero / U.mass else U.one

def signed (fe : Bool) (i : I) :=
  U.w i * U.g i / U.one - if fe then U.w i * (1-U.g i) / U.zero else 0

theorem factorPos (fe : Bool) : 0 < U.factor fe := by
  cases fe
  · exact U.high
  · exact div_pos (mul_pos U.high U.low) U.positive

theorem weight (fe : Bool) (i : I) :
    U.w i * U.residual fe i = U.factor fe * U.signed fe i := by
  have a : 0 < U.one := U.high
  have b : 0 < U.zero := U.low
  have p := U.positive
  have q : U.avg U.g = U.one/U.mass := rfl
  cases fe <;> simp [residual,offset,factor,signed,q]
  · field_simp
  · rw [U.total]
    field_simp
    ring

theorem sumSigned : ∑ i, U.signed true i = 0 := by
  have a : 0 < U.one := U.high
  have b : 0 < U.zero := U.low
  simp only [signed,ite_true,sum_sub_distrib,← sum_div]
  change U.one / U.one - U.zero / U.zero = 0
  rw [div_self a.ne',div_self b.ne',sub_self]

theorem signedGroup (fe : Bool) : ∑ i, U.signed fe i * U.g i = 1 := by
  have e (i : I) : U.signed fe i * U.g i = U.w i * U.g i / U.one := by
    have z : (1 - U.g i) * U.g i = 0 := by rw [sub_mul,one_mul,U.binary,sub_self]
    cases fe <;> simp [signed,sub_mul,div_mul_eq_mul_div,mul_assoc,U.binary,z]
  simp_rw [e,← sum_div]
  exact div_self U.high.ne'

theorem centered : ∑ i, U.w i * U.residual true i = 0 := U.center U.g

theorem norm (fe : Bool) :
    ∑ i, U.w i * (U.residual fe i)^2 = U.factor fe := by
  simp only [sq,← mul_assoc,U.weight]
  simp only [mul_assoc,← mul_sum]
  have e : ∑ i, U.signed fe i * U.residual fe i = 1 := by
    simp only [residual,mul_sub,sum_sub_distrib,← sum_mul,U.signedGroup]
    cases fe <;> simp [offset,U.sumSigned]
  rw [e,mul_one]
end Axis

end
end CausalEconometrics.Synthetic
