import ProfileInference.SynthRank

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

open Synthetic.Assignment

variable {A J : Type} [Fintype J]

def mark (s : A → ℝ) (α : ℝ) (u : J → A) (i : J) : ℝ :=
  if p (s ∘ u) i ≤ α then 1 else 0

theorem permute (s : A → ℝ) (u : J → A) (i : J) (e : Equiv.Perm J) :
    p (s ∘ u ∘ e) i = p (s ∘ u) (e i) := by
  unfold p tail
  simp only [card_filter,Function.comp_apply]
  simpa only using congrArg (fun n : ℕ => (n : ℝ) / Fintype.card J) (Equiv.sum_comp e (fun j => if |s (u (e i))| ≤ |s (u j)| then (1 : ℕ) else 0))

theorem average (s : A → ℝ) (u : J → A) {α : ℝ} (ha : 0 ≤ α) [Nonempty J] :
    ∑ i, mark s α u i ≤ α * Fintype.card J := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card J)).mp (size (s ∘ u) α ha)
  simpa only [mark,sum_boole,reject] using h

variable [Fintype A] [DecidableEq J]

/-- The joint probability mass need only be invariant to exchanges of
positions. Scores may tie and the simulated assignments may repeat. -/
theorem valid (s : A → ℝ) (q : (J → A) → ℝ) (nonneg : ∀ u, 0 ≤ q u)
    (mass : ∑ u, q u = 1)
    (exchange : ∀ i j u, q (u ∘ Equiv.swap i j) = q u) (i : J) {α : ℝ} (ha : 0 ≤ α) :
    ∑ u, q u * mark s α u i ≤ α := by
  have : Nonempty J := ⟨i⟩
  have same (j : J) :
      ∑ u, q u * mark s α u i = ∑ u, q u * mark s α u j := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl A)) _ _ ?_
    intro u
    change _ = q (u ∘ Equiv.swap i j) * mark s α (u ∘ Equiv.swap i j) j
    rw [exchange,mark,mark,permute,Equiv.swap_apply_right]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card J)
  calc
    _ = ∑ j : J, ∑ u, q u * mark s α u j := by
      simp_rw [← same]
      simp [mul_comm]
    _ = ∑ u, q u * ∑ j, mark s α u j := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ u, q u * (α * Fintype.card J) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (average s u ha) (nonneg u)
    _ = _ := by rw [← sum_mul,mass,one_mul]

omit [Fintype A] in
theorem plusOne {B : ℕ} (s : A → ℝ) (u : Option (Fin B) → A) :
    p (s ∘ u) none =
    (1 + ((univ.filter fun j => |s (u none)| ≤ |s (u (some j))|).card : ℝ)) / (B+1 : ℝ) := by
  simp only [p,tail,card_filter,Fintype.sum_option,Function.comp_apply,le_refl,ite_true,
    Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]

omit [Fintype A] in
theorem bookGrid (r : ℕ) :
    (r : ℝ)/999 ≤ 0.05 ↔ (1+(r : ℝ))/1000 ≤ 0.05 := by
  have l : (r : ℝ)/999 ≤ 0.05 ↔ r ≤ 49 := by
    constructor
    · intro h
      by_contra! bad
      have : (50:ℝ) ≤ r := by exact_mod_cast (by omega : 50 ≤ r)
      linarith
    · intro h
      have : (r:ℝ) ≤ 49 := by exact_mod_cast h
      linarith
  rw [l,← Nat.cast_le (α := ℝ) (m := r) (n := 49)]
  rw [show ((49:ℕ) : ℝ) = 49 by norm_num]
  constructor <;> intro h <;> linarith

end
end CausalEconometrics.Lottery
