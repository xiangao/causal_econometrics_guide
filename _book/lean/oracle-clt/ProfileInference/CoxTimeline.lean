import ProfileInference.CoxCompensate

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Timeline
abbrev Row (J : Type) := (J → ℝ) × ℝ × Bool
abbrev Path (J : Type) := ℕ → Row J
variable {J : Type} {n i j k : ℕ} {z : Path J} {t : ℝ}

def earlier (z : Path J) (j i : ℕ) : Prop :=
  (z j).2.1 < (z i).2.1 ∨ ((z j).2.1 = (z i).2.1 ∧ j < i)

instance (z : Path J) (j i : ℕ) : Decidable (earlier z j i) := by unfold earlier; infer_instance

def pos (n : ℕ) (z : Path J) (i : ℕ) :=
  ((range n).filter fun j => earlier z j i).card

def count (n : ℕ) (z : Path J) (t : ℝ) :=
  ((range n).filter fun j => (z j).2.1 < t).card

def cut (z : Path J) (t : ℝ) (i : ℕ) : Row J :=
  if (z i).2.1 < t then z i else ((z i).1,t,false)

theorem beforeTrans (a : earlier z i j) (b : earlier z j k) : earlier z i k := by
  unfold earlier at *
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩
  · exact Or.inl (a.trans b)
  · exact Or.inl (a.trans_eq f)
  · exact Or.inl (e.trans_lt b)
  exact Or.inr ⟨e.trans f,a.trans b⟩

theorem beforeLt (p : i < n) (a : earlier z i j) : pos n z i < pos n z j := by
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,beforeTrans (mem_filter.mp hj).2 a⟩,fun h => ?_⟩
  have w := h (mem_filter.mpr ⟨mem_range.mpr p,a⟩)
  have g := (mem_filter.mp w).2
  simp [earlier] at g

theorem posLt (z : Path J) (p : i < n) : pos n z i < n := by
  apply lt_of_lt_of_eq _ (card_range n)
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  have w := h (mem_range.mpr p)
  have g := (mem_filter.mp w).2
  simp [earlier] at g

theorem uniquePos (p : i < n) (q : j < n) (e : pos n z i = pos n z j) : i = j := by
  by_contra a
  have u : earlier z i j ∨ earlier z j i := by
    rcases lt_trichotomy (z i).2.1 (z j).2.1 with h|h|h
    · exact Or.inl (Or.inl h)
    · exact (lt_or_gt_of_ne a).imp (fun l => Or.inr ⟨h,l⟩) (fun l => Or.inr ⟨h.symm,l⟩)
    exact Or.inr (Or.inl h)
  exact u.elim (fun h => (beforeLt p h).ne e) (fun h => (beforeLt q h).ne e.symm)

theorem arrange (n : ℕ) (z : Path J) :
    ∃ o : Design.Order n, ∀ k < n, pos n z (o.index k) = k := by
  let A := {i : ℕ // i < n}
  let r (i : A) : A := ⟨pos n z i, posLt z i.property⟩
  have h : Function.Injective r := fun i j e => Subtype.ext
    (uniquePos i.property j.property (congrArg Subtype.val e))
  let : Fintype A := Fintype.ofEquiv (Fin n) ⟨fun i => ⟨i.val,i.isLt⟩,fun j => ⟨j.val,j.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,rfl⟩)
  let o : Equiv.Perm ℕ := Equiv.Perm.extendDomain e.symm (p := fun i : ℕ => i < n) (Equiv.refl A)
  have v (k : ℕ) (l : k < n) : o k = (e.symm ⟨k,l⟩).val :=
    Equiv.Perm.extendDomain_apply_subtype e.symm (p := fun i : ℕ => i < n) (Equiv.refl A) (b := k) l
  have keep (k) : k < n ↔ o k < n := by
    refine ⟨fun p => by rw [v k p];exact (e.symm _).property,fun p => ?_⟩
    let i : A := ⟨o k,p⟩
    have l : o (e i).val = o k := by
      rw [v _ (e i).property]
      exact congrArg Subtype.val (e.symm_apply_apply i)
    exact (o.injective l) ▸ (e i).property
  refine ⟨⟨o,keep⟩,fun k l => ?_⟩
  change pos n z (o k) = _
  rw [v k l]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨k,l⟩)

end Timeline

end
end CausalEconometrics.Cox
