import ProfileInference.PLRLearner

/-! Chapter 8. Restrict the treatment forest to two ordered covariates,
holding the others fixed. A split on a fixed covariate selects one child.
On either remaining axis, a threshold is specified by the first grid
index going right. Leaf values may be arbitrary reals. -/

open Finset
namespace CausalEconometrics.Forest
noncomputable section

abbrev Surface := ℕ → ℕ → ℝ

def mixed (f : Surface) (p : ℕ × ℕ) : ℝ :=
  f (p.1+1) (p.2+1) - f (p.1+1) p.2 - f p.1 (p.2+1) + f p.1 p.2

def Sparse (f : Surface) (n : ℕ) : Prop :=
  ∃ s : Finset (ℕ × ℕ), s.card ≤ n ∧ ∀ p, p ∉ s → mixed f p = 0

theorem Sparse.add {f g : Surface} {m n : ℕ} (hf : Sparse f m) (hg : Sparse g n) :
    Sparse (f + g) (m + n) := by
  obtain ⟨s, hs, fs⟩ := hf
  obtain ⟨t, ht, gt⟩ := hg
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro p hp
  have h := fs p (fun h => hp (mem_union_left _ h))
  have k := gt p (fun k => hp (mem_union_right _ k))
  simp only [mixed, Pi.add_apply] at *
  linarith

def gate (a b i : ℕ) : ℝ := if a ≤ i ∧ i < b then 1 else 0

def clip (a b c d : ℕ) (f : Surface) : Surface :=
  fun i j => gate a b i * gate c d j * f i j

private theorem flat {a b i : ℕ} (h : i ∉ ({a-1,b-1} : Finset ℕ)) :
    gate a b (i+1) = gate a b i := by
  simp only [mem_insert, mem_singleton] at h
  unfold gate
  split_ifs <;> first | rfl | omega

theorem leafBound (a b c d : ℕ) (v : ℝ) : Sparse (clip a b c d (fun _ _ => v)) 4 := by
  refine ⟨({a-1,b-1} : Finset ℕ) ×ˢ {c-1,d-1}, ?_, ?_⟩
  · rw [card_product]
    have two (i j : ℕ) : #({i,j} : Finset ℕ) ≤ 2 := by
      simpa using card_insert_le i ({j} : Finset ℕ)
    exact Nat.mul_le_mul (two _ _) (two _ _)
  rintro ⟨i,j⟩ h
  rw [mem_product] at h
  simp only [mixed,clip]
  rcases not_and_or.mp h with hi | hj
  · rw [flat hi]; ring
  · rw [flat hj]; ring

inductive Tree
  | leaf (v : ℝ)
  | row (k : ℕ) (l r : Tree)
  | col (k : ℕ) (l r : Tree)

def Tree.eval : Tree → Surface
  | .leaf v => fun _ _ => v
  | .row k l r => fun i j => if i < k then l.eval i j else r.eval i j
  | .col k l r => fun i j => if j < k then l.eval i j else r.eval i j

def Tree.depth : Tree → ℕ
  | .leaf _ => 0
  | .row _ l r | .col _ l r => max l.depth r.depth + 1

private theorem stepBound (m n : ℕ) :
    4 * 2^m + 4 * 2^n ≤ 4 * 2^(max m n + 1) := by
  have l : (2:ℕ)^m ≤ 2^max m n := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have r : (2:ℕ)^n ≤ 2^max m n := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  rw [pow_succ]
  omega

theorem Sparse.weaken {f : Surface} {m n : ℕ} (h : Sparse f m) (mn : m ≤ n) :
    Sparse f n := by
  obtain ⟨s,hs,hf⟩ := h
  exact ⟨s,hs.trans mn,hf⟩

theorem Tree.bound (t : Tree) (a b c d : ℕ) :
    Sparse (clip a b c d t.eval) (4 * 2^t.depth) := by
  induction t generalizing a b c d with
  | leaf v => exact leafBound a b c d v
  | row k l r hl hr =>
    have e : clip a b c d (row k l r).eval =
        clip a (min b k) c d l.eval + clip (max a k) b c d r.eval := by
      funext i j
      simp only [Pi.add_apply, clip, eval, gate]
      split_ifs <;> first | ring1 | omega
    rw [e]
    exact ((hl ..).add (hr ..)).weaken (stepBound _ _)
  | col k l r hl hr =>
    have e : clip a b c d (col k l r).eval =
        clip a b c (min d k) l.eval + clip a b (max c k) d r.eval := by
      funext i j
      simp only [Pi.add_apply, clip, eval, gate]
      split_ifs <;> first | ring1 | omega
    rw [e]
    exact ((hl ..).add (hr ..)).weaken (stepBound _ _)

theorem Sparse.average {ι : Type*} (s : Finset ι) (f : ι → Surface)
    {m : ℕ} (h : ∀ i, Sparse (f i) m) (c : ℝ) :
    Sparse (fun i j => (∑ t ∈ s, f t i j) / c) (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [mixed]⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu, eu⟩ := h a
    have aPart : Sparse (fun i j => f a i j / c) m := by
      refine ⟨u,hu,?_⟩
      intro p hp
      simpa only [mixed, sub_div, add_div, zero_div] using congrArg (· / c) (eu p hp)
    rw [card_insert_of_notMem ha, Nat.add_mul, one_mul, Nat.add_comm]
    convert aPart.add ih using 1
    funext i j
    simp [sum_insert ha,add_div]

/-- One fixed-size forest on the two-coordinate slice. -/
structure Ensemble where
  tree : Fin 500 → Tree
  shallow : ∀ t, (tree t).depth ≤ 5

def Ensemble.predict (F : Ensemble) : Surface :=
  fun i j => (∑ t, (F.tree t).eval i j) / 500

def cells := range 256 ×ˢ range 256

theorem Ensemble.bound (F : Ensemble) :
    Sparse (clip 0 257 0 257 F.predict) 64000 := by
  have h (t : Fin 500) : Sparse (clip 0 257 0 257 (F.tree t).eval) 128 :=
    ((F.tree t).bound ..).weaken (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right (by decide : 0 < 2) (F.shallow t)))
  have avg := Sparse.average univ _ h 500
  rw [card_univ,Fintype.card_fin] at avg
  convert avg using 1
  funext i j
  simp only [Ensemble.predict, clip, mul_div_assoc', mul_sum]

section
set_option maxRecDepth 4096

theorem mixedOnGrid {f g : Surface} (eq : ∀ i j, i ≤ 256 → j ≤ 256 → f i j = g i j)
    {p : ℕ × ℕ} (hp : p ∈ cells) : mixed f p = mixed g p := by
  simp only [cells, mem_product, mem_range] at hp
  unfold mixed
  rw [eq (p.1+1) (p.2+1) (by omega) (by omega), eq (p.1+1) p.2 (by omega) (by omega),
    eq p.1 (p.2+1) (by omega) (by omega), eq p.1 p.2 (by omega) (by omega)]

theorem Ensemble.missing (F : Ensemble) : ∃ p ∈ cells, mixed F.predict p = 0 := by
  obtain ⟨s,hs,es⟩ := F.bound
  have size : cells.card = 65536 := by rw [cells,card_product,card_range]
  obtain ⟨p,hp,np⟩ := not_subset.mp (show ¬cells ⊆ s from fun h => by
    have := card_le_card h
    omega)
  refine Exists.intro p (And.intro hp ?_)
  rw [← mixedOnGrid (f := clip 0 257 0 257 F.predict) _ hp, es p np]
  intro i j hi hj
  simp [clip,gate,show i < 257 by omega,show j < 257 by omega]

end
end
end CausalEconometrics.Forest
