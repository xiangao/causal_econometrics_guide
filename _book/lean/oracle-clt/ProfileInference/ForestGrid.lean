import ProfileInference.Forest

/-! On the chapter's rounded support, fix w1 = 0 and w2 = 1. Vary
w3 and w4 independently from 1 to 3.56 in steps of one hundredth.
All grid points are interior atoms. -/

open Finset Real
namespace CausalEconometrics.Forest
noncomputable section

def coord (i : ℕ) : ℝ := 1 + i / 100

def index (i j : ℕ) : ℝ :=
  -0.4 + 0.2 + 0.15 * coord i + 0.2 * coord j + 0.15 * coord j

def prob (u : ℝ) := u / (1 + u)

def propensity : Surface := fun i j => prob (exp (index i j))

/-- Factor the mixed difference in terms of baseline odds and the
two multipliers. The sign is strict above odds one. -/
theorem oddsMixed {u a b : ℝ} (hu : 1 < u) (ha : 1 < a) (hb : 1 < b) :
    prob (u*a*b) - prob (u*a) - prob (u*b) + prob u < 0 := by
  have h : 1 < u*a*b*u :=
    one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
      (one_lt_mul_of_lt_of_le hu ha.le) hb.le) hu.le
  have e : prob (u*a*b) - prob (u*a) - prob (u*b) + prob u =
      u*(a-1)*(b-1)*(1-u*a*b*u) / ((1+u)*(1+u*a)*(1+u*b)*(1+u*a*b)) := by
    unfold prob
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)) (by positivity)

theorem strictMixed (p : ℕ × ℕ) : mixed propensity p < 0 := by
  obtain ⟨i,j⟩ := p
  have hi : 0 < index i j := by
    unfold index coord
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have row : index (i+1) j = index i j + 0.0015 := by
    simp only [index,coord,Nat.cast_add,Nat.cast_one]; ring
  have col (k : ℕ) : index k (j+1) = index k j + 0.0035 := by
    simp only [index,coord,Nat.cast_add,Nat.cast_one]; ring
  simp only [mixed,propensity,col,row, Real.exp_add]
  exact oddsMixed (one_lt_exp_iff.mpr hi) (one_lt_exp_iff.mpr (by norm_num))
    (one_lt_exp_iff.mpr (by norm_num))

set_option maxRecDepth 4096 in
/-- A single positive lower bound works for every choice of split
indices, leaf values, training data and random seed. -/
theorem uniformGap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Ensemble, ∃ i j : ℕ, i ≤ 256 ∧ j ≤ 256 ∧
      ε ≤ |F.predict i j - propensity i j| := by
  have nonempty : cells.Nonempty := ⟨(0,0), by simp [cells]⟩
  obtain ⟨p,_,mn⟩ := exists_min_image cells (fun p => -mixed propensity p) nonempty
  refine ⟨-mixed propensity p / 4, by linarith [strictMixed p], ?_⟩
  intro F
  obtain ⟨⟨i,j⟩, h, e⟩ := F.missing
  have le := mn _ h
  simp only [cells,mem_product,mem_range] at h
  by_contra! small
  have a := abs_lt.mp (small i j (by omega) (by omega))
  have b := abs_lt.mp (small (i+1) j (by omega) (by omega))
  have c := abs_lt.mp (small i (j+1) (by omega) (by omega))
  have d := abs_lt.mp (small (i+1) (j+1) (by omega) (by omega))
  simp only [mixed] at a b c d le e
  linarith

end
end CausalEconometrics.Forest
