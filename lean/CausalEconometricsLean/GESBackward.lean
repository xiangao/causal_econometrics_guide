import CausalEconometricsLean.GESPopulation

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {k : Graph V} {f : Graph V → ℝ} [Fintype V]

theorem Population.path (p : Population g f) (path : ReflTransGen Move h k) :
    f h ≤ f k := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih =>
    cases step with
    | grow sub d => exact ih.trans (p.grows _ _ sub d).1
    | reverse d e => exact ih.trans_eq (p.equiv d (flipped d e) (reverseSame d e))

theorem Population.characterize (p : Population g f) (dg : DAG g) (d : DAG h) :
    f h = f g ↔ ReflTransGen Move g h := by
  constructor
  · intro eq
    obtain ⟨t,ord,inj⟩ := refineOrder d
    apply transform ord inj dg
    apply forwardFits ord inj
    intro i j k e
    apply (p.neutral e).mp
    exact le_antisymm (p.monotone e) ((p.maximum dg e.dag).trans_eq eq.symm)
  exact fun path => le_antisymm (p.maximum dg d) (p.path path)

/-- Look back to the last insertion. Subsequent covered reversals
may put the removable edge in a different representative. -/
theorem lastInsertion (path : ReflTransGen Move g h) :
    Same g h ∨ ∃ a b x y, Same b h ∧ AddEdge a b x y ∧ ReflTransGen Move g a := by
  classical
  induction path with
  | refl => exact .inl (Same.refl _)
  | @tail b c prior step ih =>
    by_cases eq : b = c
    · subst c;exact ih
    cases step with
    | grow sub d =>
      obtain ⟨a,i,j,s,e⟩ := peel sub d eq
      exact .inr ⟨a,c,i,j,Same.refl _,e,prior.tail (.grow s e.prior)⟩
    | reverse d e =>
      have same := reverseSame d e
      rcases ih with h|⟨a,k,i,j,old,add,path⟩
      · exact .inl (h.trans same)
      exact .inr ⟨a,k,i,j,old.trans same,add,path⟩

/-- Unless the current exact fit is in the true equivalence class,
some representative has a population-neutral deletion. -/
theorem Population.deletion (p : Population g f) (dg : DAG g) (d : DAG h)
    (best : f h = f g) (different : ¬ Same g h) :
    ∃ a b i j, Same b h ∧ AddEdge a b i j ∧ Cut g (pa a j) i j := by
  have path := (p.characterize dg d).mp best
  obtain ⟨a,b,i,j,same,e,prior⟩ := (lastInsertion path).resolve_left different
  have eq := (p.equiv e.dag d same).trans best
  have le := p.path prior
  exact ⟨a,b,i,j,same,e,(p.neutral e).mp (le_antisymm (p.monotone e) (eq.trans_le le))⟩

end CausalEconometrics.Discovery.GES
