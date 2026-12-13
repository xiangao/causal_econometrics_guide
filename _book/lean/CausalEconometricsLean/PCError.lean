import CausalEconometricsLean.PCMenu

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω Q : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Fintype Q]
  [Fintype V] [DecidableEq V] (ci : Test V) (tests : List (Finset V)) (limit : ℕ)

def fails (fit : Ω → Test V) :=
  {t | skeleton ci tests limit ≠ skeleton (fit t) tests limit ∨
    oriented ci tests limit ≠ oriented (fit t) tests limit}

/-- A finite list of error events may cover multiple comparisons, for
example both endpoint orderings of the same symmetric test. -/
theorem menuBound (fit : Ω → Test V) (wrong : Q → Set Ω)
    (cover : ∀ x y S, menu ci tests limit x y S →
      ∃ q, ∀ t, ci x y S ≠ fit t x y S → t ∈ wrong q) :
    P (fails ci tests limit fit) ≤ ∑ q, P (wrong q) := by
  apply le_trans _ (measure_iUnion_fintype_le P wrong)
  apply measure_mono
  intro t failure
  by_contra no
  have agree (x y : V) (S : Finset V) (h : menu ci tests limit x y S) :
      ci x y S = fit t x y S := by
    obtain ⟨q,e⟩ := cover x y S h
    by_contra miss
    exact no (Set.mem_iUnion.mpr ⟨q,e t miss⟩)
  obtain ⟨a,b⟩ := sameOutput ci tests agree
  exact failure.elim (fun e => e a) (fun e => e b)

/-- Joint consistency on a fixed graph follows if errors vanish on
the oracle menu, without independence of the tests. -/
theorem menuLimit (fit : ℕ → Ω → Test V) (wrong : ℕ → Q → Set Ω)
    (cover : ∀ n x y S, menu ci tests limit x y S →
      ∃ q, ∀ t, ci x y S ≠ fit n t x y S → t ∈ wrong n q)
    (vanish : ∀ q, Tendsto (fun n => P (wrong n q)) atTop (𝓝 0)) :
    Tendsto (fun n => P (fails ci tests limit (fit n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑ q, P (wrong n q)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun q _ => vanish q)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => menuBound P ci tests limit (fit n) (wrong n) (cover n))

end CausalEconometrics.Discovery.Propagation
