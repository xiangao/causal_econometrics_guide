import CausalEconometricsLean.GESChoose

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {W : Finset V} {U S : Set V} {b : V}

theorem together (e : g y z) (a : Closed g U) (hz : z ∈ U) :
    Closed (turn g y z) U := by
  intro i j f hj
  rcases turnedFamily (.inr f : family (turn g y z) j i) with h|⟨_,h⟩
  · rcases h with rfl|p
    · exact hj
    · exact a p hj
  rcases h with (rfl|p)|(rfl|p)
  · exact a e hz
  · exact a p (a e hz)
  · exact hz
  · exact a p hz

/-- If z is in the ancestral set, both original families already
share the unconditioned vertex y. The larger family is monochromatic. -/
theorem merge (e : g y z) (a : Closed g U) (hz : z ∈ U) (free : y ∉ S)
    (L : V → Prop)
    (eq : ∀ ⦃v⦄, v ∈ U → ∀ ⦃i j⦄,
      family g v i → family g v j → i ∉ S → j ∉ S → (L i ↔ L j)) :
    ∀ ⦃v⦄, v ∈ U → ∀ ⦃i j⦄, family (turn g y z) v i →
      family (turn g y z) v j → i ∉ S → j ∉ S → (L i ↔ L j) := by
  intro v hv i j h k ni nj
  by_cases u : v = y ∨ v = z
  · have part {w : V} (l : family (turn g y z) v w) (n : w ∉ S) : L w ↔ L y := by
      have p : family g y w ∨ family g z w := by
        rcases turnedFamily l with m|⟨_,m⟩
        · rcases u with rfl|rfl
          · exact .inl m
          · exact .inr m
        exact m
      exact p.elim (fun t => eq (a e hz) t (.inl rfl) n free)
        (fun t => eq hz t (.inr e) n free)
    exact (part h ni).trans (part k nj).symm
  exact eq hv ((turnedFamily h).resolve_right (fun m => u m.1))
    ((turnedFamily k).resolve_right (fun m => u m.1)) ni nj

theorem preserve (pick : Choice g W t y z) (last : Last W t y)
    (initial : Initial W t) (inj : Function.Injective t) (fit : Fits g h t W) : Fits (turn g y z) h t W := by
  intro b bw x xb no
  obtain ⟨U,L,a,hx,hb,sub,pos,neg,eq⟩ := fit bw xb no
  have inc := contain hx hb sub
  have free : y ∉ rest t x b := by
    intro hy
    have low := last.2 bw
    have le := hy.1
    exact hy.2.2 (inj (le_antisymm le low))
  by_cases hz : z ∈ U
  · exact ⟨U,L,together pick.child a hz,hx,hb,sub,pos,neg,merge pick.child a hz free L eq⟩
  have outside (v : V) (le : t v ≤ t b) : ¬ ReflTransGen g y v := by
    intro p
    obtain ⟨d,hd,path⟩ := pick.first (initial le bw) p
    exact hz (a.ancestor path (inc (show d ∈ pre t b from hd.trans le)))
  let A := {v | v ∈ U ∧ ¬ ReflTransGen g y v}
  have unchanged {v i : V} (hv : v ∈ A) : turn g y z i v ↔ g i v :=
    other (fun e => hv.2 (e.symm ▸ ReflTransGen.refl)) (fun e => hz (e ▸ hv.1))
  refine ⟨A,L,?_,⟨hx,outside x xb.le⟩,⟨hb,outside b le_rfl⟩,
    fun v hv => ⟨sub hv,outside v hv.1⟩,pos,neg,?_⟩
  · intro i j e hj
    have p := (unchanged hj).mp e
    exact ⟨a p hj.1,fun l => hj.2 (l.tail p)⟩
  intro v hv i j f k
  exact eq hv.1 (f.imp_right (unchanged hv).mp) (k.imp_right (unchanged hv).mp)

end CausalEconometrics.Discovery.GES
