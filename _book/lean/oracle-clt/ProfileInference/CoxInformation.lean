import ProfileInference.CoxScore

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

def info (r : ℕ → ℝ) (n : ℕ) (b d : J → ℝ) :=
  scoreMean n (fun i => if D.event (z i) then
    scatter n (D.weight z r i b) (fun j => lin (D.x (z j)) d) else 0)

theorem infoAt (h : Valid r n) (b d : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => D.gradient z r n (b+s • d) d)
      (-D.info z r n (b+t • d) d) t := by
  unfold gradient info scoreMean
  rw [← neg_div,← sum_neg_distrib]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i hi
  have p := D.pos z (b+t • d) h (mem_range.mp hi)
  rw [tilt] at p
  simp_rw [slope,tilt]
  by_cases e : D.event (z i) = true
  · simp only [e,↓reduceIte]
    exact information _ _ t p
  simpa [e] using hasDerivAt_const t (0:ℝ)

theorem fraction (k m : ℕ) (l : k < m) : 0 ≤ (k:ℝ)/m ∧ (k:ℝ)/m < 1 :=
  ⟨by positivity,(div_lt_one (by exact_mod_cast (Nat.zero_le k).trans_lt l)).mpr
    (by exact_mod_cast l)⟩

/-- In a pair with total failure weight F, Efron uses R and R-F/2.
This compares the two log likelihood contributions at the same b. -/
theorem pair {R F : ℝ} (p : 0 < F) (a : F ≤ R) (u v : ℝ) :
    (u-log R + (v-log (R-F/2))) - (u-log R + (v-log R)) =
      log (R/(R-F/2)) ∧ 0 < log (R/(R-F/2)) := by
  have q : 0 < R-F/2 := by linarith
  constructor
  · rw [log_div (p.trans_le a).ne' q.ne']; ring
  exact log_pos ((one_lt_div q).mpr (by linarith))

end Design

end
end CausalEconometrics.Cox
