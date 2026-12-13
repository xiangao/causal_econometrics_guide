import CausalEconometricsLean.PCLevel

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable {G : SimpleGraph V} {T : V → V → V → Prop} {r : V → ℕ}
  {a b c : V}
variable [Fintype V] {p : V → ℕ}

theorem lineOrDerived (valid : matchesColliders G.Adj T r)
    (hp : ∀ x, p x ≤ Fintype.card V)
    (ab : rankArrow G.Adj (order G T r p) a b) :
    Line G T a b ∨ Arrow G T a b := by
  by_cases h : Arrow G T a b
  · exact Or.inr h
  exact Or.inl ⟨ab.1,h,fun e => Nat.lt_asymm ab.2 (alongArrow valid hp e).2⟩

/-- A perfect order for the remaining lines, refined by the levels
of the derived arrows, realizes precisely the original collider list. -/
theorem extension (valid : matchesColliders G.Adj T r)
    (hp : ∀ x, p x ≤ Fintype.card V) (perf : Perfect G T Finset.univ p) :
    matchesColliders G.Adj T (order G T r p) := by
  constructor
  · intro i j ij
    by_cases h : Arrow G T i j
    · exact (alongArrow valid hp h).2.ne
    by_cases e : Arrow G T j i
    · exact (alongArrow valid hp e).2.ne'
    have l : Line G T i j := ⟨ij,h,e⟩
    simp only [order,sameLevel valid l,ne_eq,add_right_inj]
    exact perf.distinct i (Finset.mem_univ _) j (Finset.mem_univ _) l
  intro i j k
  constructor
  · intro t
    obtain ⟨ne,no,_⟩ := (valid.2 i j k).1 t
    exact ⟨ne,no,alongArrow valid hp (.seed ⟨k,Or.inl t⟩),
      alongArrow valid hp (.seed ⟨i,Or.inr t⟩)⟩
  rintro ⟨ne,no,ij,kj⟩
  rcases lineOrDerived valid hp ij with l|d <;> rcases lineOrDerived valid hp kj with m|e
  · have line := perf.earlier i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _)
      l m ((alongLine valid p l).mp ij.2) ((alongLine valid p m).mp kj.2) ne
    exact (no line.1).elim
  · exact (no (shield e l.symm).symm).elim
  · exact (no (shield d m.symm)).elim
  · exact (valid.2 i j k).2 ⟨ne,no,sound valid d,sound valid e⟩

/-- Choose any vertex. Every incident edge left unoriented by the
three rules can point away from that vertex simultaneously. -/
theorem sourceExtension (valid : matchesColliders G.Adj T r) (x : V) :
    ∃ q, matchesColliders G.Adj T q ∧
      ∀ y, Line G T x y → rankArrow G.Adj q x y := by
  obtain ⟨p,perf,px,bound⟩ := rooted valid Finset.univ x (Finset.mem_univ _)
  have hp (v : V) : p v ≤ Fintype.card V := by simpa using bound v (Finset.mem_univ _)
  refine ⟨_,extension valid hp perf,?_⟩
  intro y xy
  refine ⟨xy.1,(alongLine valid p xy).mpr ?_⟩
  have ne := perf.distinct x (Finset.mem_univ _) y (Finset.mem_univ _) xy
  rw [px] at ne ⊢
  exact Nat.pos_of_ne_zero ne.symm

/-- On any realizable finite input, collider seeds and R1–R3 derive
exactly the directions common to all compatible DAGs. -/
theorem complete (valid : matchesColliders G.Adj T r) (x y : V) :
    Arrow G T x y ↔ ∀ q, matchesColliders G.Adj T q → rankArrow G.Adj q x y := by
  refine ⟨fun d _ h => sound h d,?_⟩
  intro forced
  by_contra no
  have xy := forced r valid
  have l : Line G T x y := ⟨xy.1,no,fun d => Nat.lt_asymm xy.2 (sound valid d).2⟩
  obtain ⟨q,hq,orient⟩ := sourceExtension valid y
  exact Nat.lt_asymm (forced q hq).2 (orient x l.symm).2

end CausalEconometrics.Discovery.Propagation
