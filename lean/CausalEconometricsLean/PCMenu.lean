import CausalEconometricsLean.PCQueries

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [DecidableEq V] (ci : Test V) (tests : List (Finset V))

/-- All comparisons eligible under the oracle at the start of a level,
including any skipped after the first deletion witness for a pair. -/
def menu (k : ℕ) (x y : V) (S : Finset V) :=
  S.card ≤ k ∧ (remains ci tests S.card x y ∨ remains ci tests S.card y x) ∧
    ∀ w ∈ S, remains ci tests S.card x w ∧ w ≠ y

theorem legalMenu {k : ℕ} {x y : V} {S : Finset V} (h : menu ci tests k x y S) :
    x ≠ y ∧ x ∉ S ∧ y ∉ S := by
  refine ⟨?_,?_,fun e => (h.2.2 y e).2 rfl⟩
  · intro eq;subst y
    simpa [remains,diagonal] using h.2.1
  · intro e;simpa [remains,diagonal] using (h.2.2 x e).1

variable {fit : Test V} {limit : ℕ}
  (agree : ∀ x y S, menu ci tests limit x y S → ci x y S = fit x y S)
include agree

theorem onMenu (k : ℕ) (bound : k ≤ limit) (x y : V)
    (pair : remains ci tests k x y ∨ remains ci tests k y x) (S : Finset V) :
    eligible ci (search ci tests k) k x y S = eligible fit (search ci tests k) k x y S := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligible,decide_eq_true_eq]
  apply and_congr_right
  intro card
  apply and_congr_right
  intro h
  rw [agree x y S (by unfold menu; rw [card]; exact ⟨bound,pair,h⟩)]

theorem samePrefix (k : ℕ) (bound : k ≤ limit+1) :
    search ci tests k = search fit tests k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have le := Nat.le_of_succ_le_succ bound
    have prev := ih (le.trans (Nat.le_succ _))
    funext x y
    simp only [search,← prev]
    cases e : search ci tests k x y with
    | some => rfl
    | none =>
      have pair : remains ci tests k x y := e
      have same : (fun S => eligible ci (search ci tests k) k x y S ||
          eligible ci (search ci tests k) k y x S) =
          (fun S => eligible fit (search ci tests k) k x y S ||
          eligible fit (search ci tests k) k y x S) := by
        funext S
        rw [onMenu ci tests agree k le x y (.inl pair),onMenu ci tests agree k le y x (.inr pair)]
      rw [same]

theorem sameOutput [Fintype V] :
    skeleton ci tests limit = skeleton fit tests limit ∧
      oriented ci tests limit = oriented fit tests limit := by
  have s : skeleton ci tests limit = skeleton fit tests limit := by
    funext x y;unfold skeleton;rw [samePrefix ci tests agree _ le_rfl]
  have t : mark ci tests limit = mark fit tests limit := by
    funext x y z;unfold mark;rw [samePrefix ci tests agree _ le_rfl,s]
  exact ⟨s,by unfold oriented;rw [s,t]⟩

end CausalEconometrics.Discovery.Propagation
