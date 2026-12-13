import CausalEconometricsLean.PCSimplicial

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable {G : SimpleGraph V} {T : V → V → V → Prop} {r : V → ℕ}
  {a b c : V}

/-- The line neighbors preceding each vertex form a clique. -/
structure Perfect (G : SimpleGraph V) (T : V → V → V → Prop) (S : Finset V)
    (q : V → ℕ) : Prop where
  distinct : ∀ i ∈ S, ∀ j ∈ S, Line G T i j → q i ≠ q j
  earlier : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Line G T i j → Line G T k j →
    q i < q j → q k < q j → i ≠ k → Line G T i k

theorem lastVertex [DecidableEq V] (S : Finset V) (z : V)
    (sz : Simplicial G T S z) (p : V → ℕ) (h : Perfect G T (S.erase z) p)
    (bound : ∀ v ∈ S.erase z, p v < S.card) :
    Perfect G T S (fun v => if v = z then S.card else p v) := by
  constructor
  · intro i hi j hj ij
    by_cases iz : i = z
    · subst i
      simpa only [if_pos rfl,if_neg ij.1.ne.symm] using
        (bound j (Finset.mem_erase.mpr ⟨ij.1.ne.symm,hj⟩)).ne'
    by_cases jz : j = z
    · subst j
      simpa only [if_pos rfl,if_neg iz] using
        (bound i (Finset.mem_erase.mpr ⟨iz,hi⟩)).ne
    simp only [if_neg iz,if_neg jz]
    exact h.distinct i (Finset.mem_erase.mpr ⟨iz,hi⟩) j (Finset.mem_erase.mpr ⟨jz,hj⟩) ij
  · intro i hi j hj k hk ij kj li lk ne
    by_cases jz : j = z
    · subst j; exact sz i hi k hk ij kj ne
    have jm := Finset.mem_erase.mpr ⟨jz,hj⟩
    rw [if_neg jz] at li lk
    have iz : i ≠ z := by
      intro eq;rw [if_pos eq] at li;exact Nat.lt_asymm li (bound j jm)
    have kz : k ≠ z := by
      intro eq;rw [if_pos eq] at lk;exact Nat.lt_asymm lk (bound j jm)
    rw [if_neg iz] at li
    rw [if_neg kz] at lk
    exact h.earlier i (Finset.mem_erase.mpr ⟨iz,hi⟩) j jm
      k (Finset.mem_erase.mpr ⟨kz,hk⟩) ij kj li lk ne

/-- Choose any vertex to precede all its line neighbors. -/
theorem rooted (valid : matchesColliders G.Adj T r)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    ∃ p, Perfect G T S p ∧ p x = 0 ∧ ∀ v ∈ S, p v ≤ S.card := by
  classical
  by_cases h : ∃ v ∈ S, v ∉ ({x} : Finset V)
  · have cl : Clique G T {x} := by
      intro u hu v hv ne
      simp only [Finset.mem_singleton] at hu hv
      exact (ne (hu.trans hv.symm)).elim
    obtain ⟨z,hz,nz,sz⟩ := outside valid S _ cl h
    have ne : x ≠ z := (show z ≠ x by simpa using nz).symm
    obtain ⟨p,hp,px,b⟩ := rooted valid (S.erase z) x (Finset.mem_erase.mpr ⟨ne,hx⟩)
    have lt (v : V) (hv : v ∈ S.erase z) : p v < S.card :=
      (b v hv).trans_lt (Finset.card_erase_lt_of_mem hz)
    refine ⟨_,lastVertex S z sz p hp lt,by simpa [ne] using px,?_⟩
    intro v hv
    by_cases vz : v = z
    · simp [vz]
    simpa only [if_neg vz] using (lt v (Finset.mem_erase.mpr ⟨vz,hv⟩)).le
  · have one (v : V) (hv : v ∈ S) : v = x := by
      by_contra no;exact h ⟨v,hv,by simpa using no⟩
    refine ⟨fun _ => 0,⟨?_,?_⟩,rfl,fun _ _ => Nat.zero_le _⟩
    · intro i hi j hj ij;exact (ij.1.ne ((one i hi).trans (one j hj).symm)).elim
    · intro i hi j hj k hk ij kj li;exact (Nat.lt_irrefl _ li).elim
termination_by S.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hz

end CausalEconometrics.Discovery.Propagation
