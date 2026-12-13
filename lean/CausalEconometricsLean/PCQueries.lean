import CausalEconometricsLean.PCStable

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [DecidableEq V] {ci cj : Test V} (tests : List (Finset V))

theorem diagonal (ci : Test V) (k : ℕ) (x : V) : search ci tests k x x = some ∅ := by
  induction k with
  | zero => simp [search]
  | succ k ih => simp [search,ih]

def Agree (ci cj : Test V) := ∀ x y S, x ≠ y → x ∉ S → y ∉ S → ci x y S = cj x y S

theorem sameTests (agree : Agree ci cj) (k : ℕ) (x y : V) (ne : x ≠ y) (S : Finset V) :
    eligible ci (search ci tests k) k x y S = eligible cj (search ci tests k) k x y S := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligible,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  have nx : x ∉ S := fun e => by simpa [diagonal] using (h x e).1
  have ny : y ∉ S := fun e => (h y e).2 rfl
  rw [agree x y S ne nx ny]

theorem sameTable (agree : Agree ci cj) (k : ℕ) : search ci tests k = search cj tests k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x y
    by_cases ne : x = y
    · subst x; rw [diagonal,diagonal]
    have same : (fun S => eligible ci (search ci tests k) k x y S ||
        eligible ci (search ci tests k) k y x S) =
        (fun S => eligible cj (search ci tests k) k x y S ||
        eligible cj (search ci tests k) k y x S) := by
      funext S
      rw [sameTests tests agree k x y ne,sameTests tests agree k y x (Ne.symm ne)]
    simp only [search,← ih,same]

variable [Fintype V] {d : V → V → Prop} [DecidableRel d]

/-- Oracle agreement is needed only for distinct endpoints outside
the conditioning set. Entries at all other arguments are unrestricted. -/
theorem legalPC (ci : Test V) (k : ℕ)
    (oracle : ∀ x y S, x ≠ y → x ∉ S → y ∉ S → (ci x y S = true ↔
      ¬ ∃ z, (d x z ∨ d z x) ∧ OpenWalkFrom d (↑S) x z y))
    (all : ∀ S, S ∈ tests) {r : V → ℕ} (topo : ∀ i j, d i j → r i < r j)
    (degree : ∀ a, (Finset.univ.filter (fun w => d w a)).card ≤ k)
    (x y : V) :
    (skeleton ci tests k x y = true ↔ adjacent d x y) ∧
    ((x,y) ∈ oriented ci tests k ↔
      ∀ q, matchesColliders (adjacent d) (collider d) q → rankArrow (adjacent d) q x y) := by
  classical
  let f : Test V := fun i j S => decide
    (¬ ∃ z, (d i z ∨ d z i) ∧ OpenWalkFrom d (↑S) i z j)
  have ex : Exact f d := fun _ _ _ => decide_eq_true_iff
  have same : Agree ci f := fun i j S ne hi hj =>
    Bool.eq_iff_iff.mpr ((oracle i j S ne hi hj).trans (ex i j S).symm)
  have h := oraclePC f tests k ex all topo degree x y
  unfold oriented mark skeleton at h ⊢
  rw [sameTable tests same]
  exact h

end CausalEconometrics.Discovery.Propagation
