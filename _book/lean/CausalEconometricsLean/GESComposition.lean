import CausalEconometricsLean.GESTransform

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {P S U W : Set V} {L M : V → Prop} {b : V}

def Monochrome (g : Graph V) (P U : Set V) (L : V → Prop) :=
  ∀ ⦃v⦄, v ∈ U → ∀ ⦃i j⦄, family g v i → family g v j →
    i ∉ P → j ∉ P → (L i ↔ L j)

def part (U W : Set V) (L : V → Prop) := {v | v ∈ U ∧ (v ∈ W ∨ L v)}

theorem partClosed (a : Closed g U) (c : Closed g W) (s : P ⊆ W)
    (e : Monochrome g P U L) : Closed g (part U W L) := by
  rintro i j ij ⟨ju,jw|lj⟩
  · exact ⟨a ij ju,.inl (c ij jw)⟩
  refine ⟨a ij ju,?_⟩
  by_cases iw : i ∈ W
  · exact .inl iw
  have ni : i ∉ P := fun h => iw (s h)
  have nj : j ∉ P := fun h => iw (c ij (s h))
  exact .inr ((e ju (.inr ij) (.inl rfl) ni nj).mpr lj)

theorem blend (a : Closed g U) (c : Closed g W) (s : P ⊆ W)
    (e : Monochrome g P U L) (f : Monochrome g P W M) :
    Monochrome g P (part U W L) (fun i => (i ∈ U ∧ L i) ∨ (i ∈ W ∧ M i)) := by
  intro v hv i j vi vj ni nj
  have u {w} (vw : family g v w) : w ∈ U := by
    rcases vw with rfl|p
    · exact hv.1
    · exact a p hv.1
  have eq := e hv.1 vi vj ni nj
  by_cases vw : v ∈ W
  · have w {k} (vk : family g v k) : k ∈ W := by
      rcases vk with rfl|p
      · exact vw
      · exact c p vw
    simp only [u vi,u vj,w vi,w vj,true_and,eq,f vw vi vj ni nj]
  have pos := hv.2.resolve_left vw
  have nv : v ∉ P := fun h => vw (s h)
  have p := (e hv.1 vi (.inl rfl) ni nv).mpr pos
  exact iff_of_true (.inl ⟨u vi,p⟩) (.inl ⟨u vj,eq.mp p⟩)

/-- Two separations sharing a response give a common color partition.
In particular an additional independent predecessor may be conditioned on. -/
theorem compose (cx : Cut g P x b) (cy : Cut g P y b) :
    Cut g (insert y P) x b := by
  obtain ⟨U,L,a,hx,hb,pu,l,nl,e⟩ := cx
  obtain ⟨W,M,c,hy,kb,pw,m,nm,f⟩ := cy
  let A := part U W L ∪ part W U M
  let B := fun i => (i ∈ U ∧ L i) ∨ (i ∈ W ∧ M i)
  have ca := partClosed a c pw e
  have cc := partClosed c a pu f
  refine ⟨A,B,fun _ _ p hj => hj.imp (ca p) (cc p),
    .inl ⟨hx,.inr l⟩,.inl ⟨hb,.inl kb⟩,?_,.inl ⟨hx,l⟩,
    fun q => q.elim (fun r => nl r.2) (fun r => nm r.2),?_⟩
  · rintro i (rfl|h)
    · exact .inr ⟨hy,.inr m⟩
    · exact .inl ⟨pu h,.inl (pw h)⟩
  intro v hv i j vi vj ni nj
  have p : i ∉ P := fun t => ni (.inr t)
  have q : j ∉ P := fun t => nj (.inr t)
  rcases hv with hu|hw
  · exact blend a c pw e f hu vi vj p q
  · simpa only [B,or_comm] using blend c a pu f e hw vi vj p q

end CausalEconometrics.Discovery.GES
