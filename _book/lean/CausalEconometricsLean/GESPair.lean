import CausalEconometricsLean.GESMinor

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Matrix
open scoped Classical

variable {x y : V} {P : Finset V} {S : Matrix V V ℝ}

theorem singleFactor (pos : 0 < covarianceMinor S P) (hx : x ∉ P) :
    covarianceMinor S (insert x P) = covarianceMinor S P * regressionVariance S P x := by
  let f : P ⊕ Unit → (insert x P : Finset V) :=
    Sum.elim (fun i => ⟨i,Finset.mem_insert_of_mem i.property⟩)
      (fun _ => ⟨x,Finset.mem_insert_self _ _⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) e
      · have a := congrArg Subtype.val e
        exact congrArg Sum.inl (Subtype.ext a)
      · exact (hx ((show i.val = x from congrArg Subtype.val e) ▸ i.property)).elim
      · exact (hx ((show j.val = x from congrArg Subtype.val e.symm) ▸ j.property)).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · rintro ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl|m
      · exact ⟨.inr (),rfl⟩
      exact ⟨.inl ⟨i,m⟩,rfl⟩
  have q := splitMinor pos (fun _ : Unit => x) (Equiv.ofBijective f bij)
    (fun _ => rfl) (fun _ => rfl)
  rw [det_unique] at q
  exact q

theorem pairFactor (pos : 0 < covarianceMinor S P) (sym : S.IsSymm)
    (h : Legal (x,y,P)) :
    covarianceMinor S (insert y (insert x P)) = covarianceMinor S P *
      (regressionVariance S P x * regressionVariance S P y - (condCov S P x y)^2) := by
  obtain ⟨ne,hx,hy⟩ := h
  let Q := insert y (insert x P)
  let v : Fin 2 → Q := ![⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
    ⟨y,Finset.mem_insert_self _ _⟩]
  let f : P ⊕ Fin 2 → Q := Sum.elim
    (fun i => ⟨i,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i.property)⟩) v
  have outside (i : Fin 2) : (v i).val ∉ P := by fin_cases i; exact hx; exact hy
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) e
      · have a := congrArg Subtype.val e
        exact congrArg Sum.inl (Subtype.ext a)
      · exact (outside j ((show i.val = (v j).val from congrArg Subtype.val e) ▸ i.property)).elim
      · exact (outside i ((show j.val = (v i).val from congrArg Subtype.val e.symm) ▸ j.property)).elim
      · fin_cases i <;> fin_cases j
        · rfl
        · exact (ne (congrArg Subtype.val e)).elim
        · exact (ne (congrArg Subtype.val e.symm)).elim
        · rfl
    · rintro ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl|m
      · exact ⟨.inr 1,rfl⟩
      rcases Finset.mem_insert.mp m with rfl|k
      · exact ⟨.inr 0,rfl⟩
      exact ⟨.inl ⟨i,k⟩,rfl⟩
  have q := splitMinor pos (fun i => (v i).val) (Equiv.ofBijective f bij)
    (fun _ => rfl) (fun _ => rfl)
  rw [det_fin_two] at q
  rw [sq]
  simpa only [submatrix_apply,v,Matrix.cons_val_zero,Matrix.cons_val_one,diagonal,
    symmetry sym P x y] using q

end CausalEconometrics.Discovery.GES
