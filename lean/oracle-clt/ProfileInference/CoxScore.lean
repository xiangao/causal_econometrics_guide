import ProfileInference.CoxDesign

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

def slope (r : ℕ → ℝ) (n i : ℕ) (b d : J → ℝ) :=
  if D.event (z i) then lin (D.x (z i)) d -
    center n (D.weight z r i b) (fun j => lin (D.x (z j)) d) else 0

def gradient (r : ℕ → ℝ) (n : ℕ) (b d : J → ℝ) :=
  scoreMean n (fun i => D.slope z r n i b d)

theorem derivative (h : Valid r n) (a : i < n) (b d : J → ℝ) (t : ℝ) :
    HasDerivAt (fun u => D.contribution z r n i (b + u • d))
      (D.slope z r n i (b + t • d) d) t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt a
  by_cases e : D.event (z i) = true
  · have l (s : ℝ) := D.pos z (b+s • d) h a
    simp_rw [tilt] at l
    have step (s : ℝ) : D.contribution z r n i (b+s • d) =
        term n (D.weight z r i b) (fun j => lin (D.x (z j)) d)
          (lin (D.x (z i)) b) (lin (D.x (z i)) d) s + log n := by
      rw [contribution,ite_eq_left e,linear,denom,tilt]
      rw [show ∀ w, scoreMean n w = total n w / n from fun _ => rfl]
      rw [log_div (l s).ne' hn.ne']
      unfold term total
      ring
    simp_rw [step]
    rw [slope,ite_eq_left e,tilt]
    exact (score _ _ _ t (l t)).add_const _
  simpa [contribution,slope,e] using hasDerivAt_const t (0:ℝ)

theorem gradientAt (h : Valid r n) (b d : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => D.objective z r n (b+s • d))
      (D.gradient z r n (b+t • d) d) t := by
  unfold objective gradient scoreMean
  exact (HasDerivAt.fun_sum (fun i hi => D.derivative z h (mem_range.mp hi) b d t)).div_const _

theorem upperRow (h : Valid r n) (a : i < n) (b c : J → ℝ) :
    D.contribution z r n i c - D.contribution z r n i b ≤ D.slope z r n i b (c-b) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast ((Nat.zero_le i).trans_lt a).ne'
  have p := D.pos z b h a
  have q := D.pos z c h a
  have k := tangent (v := fun j => lin (D.x (z j)) (c-b)) p q
    (fun j _ => D.nonneg z b h a j) (fun j _ => by
      simp only [weight,delta, mul_assoc,← exp_add,add_sub_cancel])
  unfold contribution slope
  split
  · rw [delta,denom,denom,show ∀ w, scoreMean n w = total n w / n from fun _ => rfl,
      show ∀ w, scoreMean n w = total n w / n from fun _ => rfl,
      log_div q.ne' hn,log_div p.ne' hn]
    linarith
  simp

theorem upper (h : Valid r n) (b c : J → ℝ) :
    D.objective z r n c - D.objective z r n b ≤ D.gradient z r n b (c-b) := by
  unfold objective gradient scoreMean
  rw [← sub_div,← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i hi =>
    D.upperRow z h (mem_range.mp hi) b c)) (Nat.cast_nonneg _)

end Design

end
end CausalEconometrics.Cox
