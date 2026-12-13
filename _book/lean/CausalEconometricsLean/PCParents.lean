import CausalEconometricsLean.Discovery

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

/-- Derivability using the exact unshielded colliders and the three rules. -/
abbrev Arrow (G : SimpleGraph V) (T : V → V → V → Prop) :=
  PCOrientation (fun i j => ∃ k, T i j k ∨ T k j i) G.Adj
    (fun i j k => i ≠ k ∧ ¬ G.Adj i k ∧ ¬ T i j k)

def Line (G : SimpleGraph V) (T : V → V → V → Prop) (x y : V) :=
  G.Adj x y ∧ ¬ Arrow G T x y ∧ ¬ Arrow G T y x

variable {G : SimpleGraph V} {T : V → V → V → Prop} {r : V → ℕ}
  {a b c : V}

theorem Line.symm (e : Line G T a b) : Line G T b a := ⟨e.1.symm,e.2.2,e.2.1⟩

theorem sound (valid : matchesColliders G.Adj T r) (ab : Arrow G T a b) :
    rankArrow G.Adj r a b := by
  apply pcPropagationSound (rankArrow G.Adj r) _ _ _ _ ab
  · intro i path
    have increases {u v : V} (p : Relation.TransGen (rankArrow G.Adj r) u v) : r u < r v := by
      induction p with
      | single h => exact h.2
      | tail _ h ih => exact ih.trans h.2
    exact (lt_irrefl _) (increases path)
  · rintro i j ⟨k,h | h⟩
    · exact ((valid.2 i j k).1 h).2.2.1
    · exact ((valid.2 k j i).1 h).2.2.2
  · intro i j edge
    rcases lt_or_gt_of_ne (valid.1 i j edge) with h|h
    · exact Or.inl ⟨edge,h⟩
    · exact Or.inr ⟨edge.symm,h⟩
  · rintro i j k ⟨ne,no,unmarked⟩
    exact ⟨fun e => no (e.elim (fun p => p.1) (fun p => p.1.symm)),
      fun e => unmarked ((valid.2 i j k).2 ⟨ne,no,e⟩)⟩

theorem shield (ab : Arrow G T a b) (bc : Line G T b c) : G.Adj a c := by
  by_contra no
  have ne : a ≠ c := fun h => bc.2.2 (h ▸ ab)
  by_cases h : T a b c
  · exact bc.2.2 (.seed ⟨a,Or.inr h⟩)
  exact bc.2.1 (.r1 ab bc.1 ⟨ne,no,h⟩)

/-- Every forced parent of one endpoint of an unoriented edge is a
forced parent of the other endpoint. No triangle exclusion is needed. -/
theorem propagate (valid : matchesColliders G.Adj T r)
    (ab : Arrow G T a b) (bc : Line G T b c) : Arrow G T a c := by
  induction ab generalizing c with
  | @seed a b h =>
    obtain ⟨d,hd⟩ := h
    have seeds : Arrow G T a b ∧ Arrow G T d b :=
      ⟨.seed ⟨d,hd⟩,.seed ⟨a,hd.symm⟩⟩
    have pair : a ≠ d ∧ ¬ G.Adj a d := by
      rcases hd with p|p
      · exact ⟨((valid.2 a b d).1 p).1,((valid.2 a b d).1 p).2.1⟩
      · obtain ⟨ne,no,_⟩ := (valid.2 d b a).1 p
        exact ⟨ne.symm,fun e => no e.symm⟩
    by_cases h : T a c d
    · exact .seed ⟨d,Or.inl h⟩
    exact (bc.2.2 (.r3 seeds.1 seeds.2 bc.1.symm (shield seeds.1 bc)
      (shield seeds.2 bc) ⟨pair.1,pair.2,h⟩)).elim
  | @r1 p a b pa edge triple ih =>
    have ac := shield (.r1 pa edge triple) bc
    by_cases h : Arrow G T a c
    · exact h
    have line : Line G T a c := ⟨ac,h,fun ca => bc.2.2 (.r2 ca (.r1 pa edge triple) bc.1.symm)⟩
    have pc := ih line
    exact (triple.2.1 (shield pc bc.symm)).elim
  | r2 ax xb e _ ih => exact .r2 ax (ih bc) (shield (.r2 ax xb e) bc)
  | r3 xb yb e xa ya nc ih jh =>
    exact .r3 (ih bc) (jh bc) (shield (.r3 xb yb e xa ya nc) bc) xa ya nc

/-- Restricting an existing compatible order to the line graph gives
a clique of earlier line neighbors at each vertex. -/
theorem earlierClique (valid : matchesColliders G.Adj T r)
    (ab : Line G T a b) (cb : Line G T c b)
    (ha : r a < r b) (hc : r c < r b) (ne : a ≠ c) : Line G T a c := by
  have ac : G.Adj a c := by
    by_contra no
    exact ab.2.1 (.seed ⟨c,Or.inl ((valid.2 a b c).2
      ⟨ne,no,⟨ab.1,ha⟩,⟨cb.1,hc⟩⟩)⟩)
  exact ⟨ac,fun h => ab.2.1 (propagate valid h cb),
    fun h => cb.2.1 (propagate valid h ab)⟩

end CausalEconometrics.Discovery.Propagation
