import CausalEconometricsLean.MAGTriple

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {m : Mixed V} {L : V → Prop}

/-- Possible-D-SEP uses the preliminary graph. A new step is permitted
when the preceding triple forms a triangle or a provisional collider. -/
inductive PossiblePath (h : Graph V) (record : V → V → Set V) (O : Set V) (x : V) :
    Set V → V → V → Prop where
  | first {i} : x ∈ O → i ∈ O → h x i → x ≠ i → PossiblePath h record O x {x} x i
  | next {U i j k} : PossiblePath h record O x U i j →
      (h i k ∨ j ∉ record i k) → k ∈ O → h j k → j ≠ k → k ∉ U →
      PossiblePath h record O x (insert j U) j k

def possible (h : Graph V) (record : V → V → Set V) (O : Set V) (x : V) :=
  {i | ∃ U j, PossiblePath h record O x U j i}

variable {h : Graph V} {record : V → V → Set V}

theorem Collider.possiblePath (p : Collider m A x U i j)
    (d : Preliminary m O h record) (s : Maximal m O) :
    PossiblePath h record O x U i j := by
  induction p with
  | first _ _ e ne =>
    exact .first (s.ends e).1 (s.ends e).2.1 (d.keeps s e) ne
  | @next U i j k path l r _ e ne fresh ih =>
    have seen : i ∈ U := by cases path <;> simp
    have turn := d.turn s path.last.2.1 e (fun eq => fresh (eq ▸ seen)) ⟨l,r⟩
    exact .next ih turn (s.ends e).2.1 (d.keeps s e) ne fresh

theorem containsDsep (s : Maximal m O) (d : Preliminary m O h record) :
    Dsep m x y ⊆ possible h record O x := by
  rintro i ⟨U,j,p⟩
  exact ⟨U,j,p.possiblePath d s⟩

/-- One endpoint's menu suffices, even if the preliminary graph has
arbitrary extra edges. The pruning search may use any larger menu. -/
theorem completeMenu (s : Maximal m O) (d : Preliminary m O h record)
    (ox : x ∈ O) (oy : y ∈ O) (ne : x ≠ y) (menu : possible h record O x ⊆ W) :
    m.edge x y ↔ h x y ∧
      ∀ S ⊆ W, Legal O x y S → ¬ Separated m O S x y := by
  refine ⟨fun e => ⟨d.keeps s e,fun _ _ ok => adjacentConnected e ok⟩,?_⟩
  rintro ⟨_,kept⟩
  by_contra miss
  obtain ⟨ok,cut⟩ := s.separator ox oy ne miss
  exact kept _ ((containsDsep s d).trans menu) ok cut

def OracleDeletions (g : Graph V) (O : Set V) (h : Graph V) (record : V → V → Set V) :=
  ∀ ⦃i j⦄, i ∈ O → j ∈ O → i ≠ j → ¬ h i j →
    Legal O i j (record i j) ∧ Cut g (record i j) i j

theorem preliminary (dag : DAG g) (d : OracleDeletions g O h record) :
    Preliminary (project g O) O h record := by
  intro i j oi oj ne miss
  obtain ⟨ok,cut⟩ := d oi oj ne miss
  exact ⟨ok,downCut dag oi oj ok cut⟩

/-- Chapter 22, FCI phases 1–3. Compare a search using only
observed tests in the full DAG with its maximal ancestral projection. -/
theorem fciSkeleton (dag : DAG g) (d : OracleDeletions g O h record)
    (ox : x ∈ O) (oy : y ∈ O) (ne : x ≠ y) :
    (project g O).edge x y ↔ h x y ∧
      ∀ S ⊆ possible h record O x, Legal O x y S → ¬ Cut g S x y := by
  rw [completeMenu (projected dag) (preliminary dag d) ox oy ne (Set.Subset.refl _)]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun s => not_congr (projection dag ox oy s)

/-- For RFCI, all deletions supported by exact observed tests preserve
the true skeleton. Additional adjacencies are permitted. -/
theorem rfciContains (dag : DAG g) (d : OracleDeletions g O h record)
    (e : (project g O).edge x y) : h x y :=
  (preliminary dag d).keeps (projected dag) e

end CausalEconometrics.LatentDiscovery.Projection
