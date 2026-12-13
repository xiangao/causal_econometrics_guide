import ProfileInference.SynthBook

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

variable {I T : Type} [Fintype I] [Fintype T] (U : Axis I) (V : Axis T)

/-- Scale high and low groups independently. In particular one can normalize
each arm to total one without changing any regression coefficient of interest. -/
theorem Axis.rescale (A : Axis I) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hg : ∀ i, A.g i = U.g i)
    (hw : ∀ i, A.w i = U.w i * (r * U.g i + s * (1 - U.g i)))
    (fe : Bool) (i : I) : U.signed fe i = A.signed fe i := by
  have e (j : I) : U.g j ^ 2 = U.g j := by rw [sq,U.binary]
  have h (j : I) : A.w j * A.g j = r * (U.w j * U.g j) := by
    rw [hw,hg]
    linear_combination U.w j * (r - s) * e j
  have l (j : I) : A.w j * (1-A.g j) = s * (U.w j * (1-U.g j)) := by
    rw [hw,hg]
    linear_combination U.w j * (s - r) * e j
  have a : A.one = r * U.one := by simp only [Axis.one,h,← mul_sum]
  have b : A.zero = s * U.zero := by simp only [Axis.zero,l,← mul_sum]
  unfold Axis.signed
  rw [h,l,a,b,mul_div_mul_left _ _ hr.ne',mul_div_mul_left _ _ hs.ne']

/-- At fixed donor weights, the difference between SC and its version
with unit effects is precisely the weighted pre-period gap. -/
theorem addingUnits (Y : Panel I T) :
    contrast U V false Y - contrast U V true Y = before U V Y := by
  have sc := (syntheticControl U V Y _).mp ((unique U V false Y _).mpr rfl)
  have sd := (syntheticDiD U V Y _).mp ((unique U V true Y _).mpr rfl)
  rw [sc,sd]
  ring

end
end CausalEconometrics.Synthetic
