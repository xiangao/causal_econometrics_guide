import CausalEconometricsLean.GESPrefix

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable [Fintype V]

theorem refineOrder (dag : DAG h) : ∃ t, Ordered h t ∧ Function.Injective t := by
  obtain ⟨r,ord⟩ := dag
  let f := Fintype.equivFin V
  let t := fun u => r u * Fintype.card V + (f u).val
  have increasing {i j : V} (lt : r i < r j) : t i < t j := by
    have e := Nat.mul_le_mul_right (Fintype.card V) lt
    rw [Nat.succ_mul] at e
    have k := (f i).isLt
    unfold t
    omega
  refine ⟨t,fun _ _ e => increasing (ord e),?_⟩
  intro i j eq
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · exact ((increasing h).ne eq).elim
  · apply f.injective
    apply Fin.ext
    unfold t at eq
    rw [h] at eq
    exact Nat.add_left_cancel eq
  exact ((increasing h).ne eq.symm).elim

theorem transformPrefix (target : Ordered h t) (inj : Function.Injective t)
    (W : Finset V) (ini : Initial W t) (g : Graph V) (dag : DAG g)
    (a : Closed g W) (fit : Fits g h t W) (fixed : Fixes g h W) :
    ReflTransGen Move g h := by
  classical
  by_cases empty : W = ∅
  · have e : g = h := by
      funext i j
      exact propext (fixed (by simp [empty]))
    rw [e]
  obtain ⟨y,yw,hi⟩ := W.exists_max_image t (Finset.nonempty_iff_ne_empty.mpr empty)
  have last : Last W t y := ⟨yw,fun _ e => hi _ e⟩
  obtain ⟨k,path,kd,kc,kf,ke,s⟩ := sink inj ini last g dag a fit fixed
  have rest := dropSink kc s
  have prior := dropLast inj ini last
  have j := joined kd target rest
  have extn : Move k (join k h (W.erase y)) := .grow (addLast kd inj last kc kf ke) j
  apply (path.tail extn).trans
  apply transformPrefix target inj (W.erase y) prior _ j _
    (trim kf (Finset.erase_subset _ _) prior rest)
  · intro i v out; simp [join,out]
  · intro i v e hv
    have m : v ∈ W.erase y := hv
    apply rest _ hv
    simpa [join,m] using e
termination_by W.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem yw

/-- The ordered pairwise moral separations suffice for a transformation
by edge insertions and covered reversals. -/
theorem transform (target : Ordered h t) (inj : Function.Injective t)
    (dag : DAG g) (fit : Fits g h t Finset.univ) : ReflTransGen Move g h :=
  transformPrefix target inj Finset.univ (fun _ _ _ _ => Finset.mem_univ _) g dag
    (fun _ _ _ _ => Finset.mem_univ _) fit (fun _ _ e => (e (Finset.mem_univ _)).elim)

end CausalEconometrics.Discovery.GES
