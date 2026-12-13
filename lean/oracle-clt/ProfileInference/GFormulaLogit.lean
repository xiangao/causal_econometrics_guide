module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

@[expose] public section

open Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

def treat (x : ℝ) := sigmoid (-1/2+4*x/5)

theorem increasing : StrictMono treat :=
  fun _ _ h => sigmoid_strictMono (by linarith)

theorem bounded (a b : ℝ) : (treat a-treat b)^2 ≤ (a-b)^2/25 := by
  have step (x y : ℝ) (h : x < y) : treat y - treat x ≤ (y-x)/5 := by
    have slope (u : ℝ) : HasDerivAt treat
        (treat u*(1-treat u)*(4/5)) u := by
      have p : HasDerivAt (fun x : ℝ => -1/2+4*x/5) (4/5) u := by
        simpa using ((((hasDerivAt_id u).const_mul 4).div_const 5).const_add (-1/2))
      exact (hasDerivAt_sigmoid _).comp u p
    have c := continuous_iff_continuousAt.mpr fun u => (slope u).continuousAt
    obtain ⟨u,_,e⟩ := exists_hasDerivAt_eq_slope _ _ h c.continuousOn (fun u _ => slope u)
    have t : (treat y - treat x)/(y-x) ≤ 1/5 := by
      rw [← e]
      nlinarith [sq_nonneg (treat u-1/2)]
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp t]
  rcases lt_trichotomy a b with h|h|h
  · nlinarith [step a b h, increasing h,
      sq_le_sq₀ (sub_nonneg.mpr (increasing h).le) (show 0 ≤ (b-a)/5 by linarith) |>.mpr (step a b h)]
  · simp [h]
  · nlinarith [sq_le_sq₀ (sub_nonneg.mpr (increasing h).le)
      (show 0 ≤ (a-b)/5 by linarith) |>.mpr (step b a h)]

theorem noise (x : ℝ) : 21/100-2*x^2/25 ≤ treat x*(1-treat x) := by
  have h := bounded x (5/8)
  rw [show treat (5/8) = 1/2 by norm_num [treat,sigmoid_zero]] at h
  nlinarith [sq_nonneg (x+5/8)]

def change (x a v : ℝ) := treat (x/2+a+v) - treat (1/2+v)

theorem comparison (x a v r : ℝ) (ha : a = 0 ∨ a = 1) :
    2 * (r * change x a v) ≤ r^2 + (x^2+1)/50 := by
  have h := bounded (x/2+a+v) (1/2+v)
  have e : (change x a v)^2 ≤ (x^2+1)/50 := by
    unfold change
    rcases ha with ha|ha <;> subst a <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  nlinarith [sq_nonneg (r-change x a v)]

def selection (x a v : ℝ) := v * (treat (x/2+a+v)-treat (x/2+a))

theorem selectedShock (x a v : ℝ) (h : v ≠ 0) : 0 < selection x a v := by
  rcases lt_or_gt_of_ne h with l|l
  · exact mul_pos_of_neg_of_neg l (sub_neg.mpr (increasing (by linarith)))
  exact mul_pos l (sub_pos.mpr (increasing (by linarith)))

end
end CausalEconometrics.GFormula
