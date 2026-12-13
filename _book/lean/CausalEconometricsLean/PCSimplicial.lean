import CausalEconometricsLean.PCParents

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable {G : SimpleGraph V} {T : V → V → V → Prop} {r : V → ℕ}
  {a b c : V}

def Simplicial (G : SimpleGraph V) (T : V → V → V → Prop) (S : Finset V) (x : V) :=
  ∀ u ∈ S, ∀ v ∈ S, Line G T u x → Line G T v x → u ≠ v → Line G T u v

def Clique (G : SimpleGraph V) (T : V → V → V → Prop) (S : Finset V) :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Line G T u v

theorem highest (valid : matchesColliders G.Adj T r)
    {S : Finset V} {x : V} (top : ∀ u ∈ S, r u ≤ r x) : Simplicial G T S x := by
  intro u hu v hv ux vx ne
  exact earlierClique valid ux vx
    (lt_of_le_of_ne (top u hu) (valid.1 u x ux.1))
    (lt_of_le_of_ne (top v hv) (valid.1 v x vx.1)) ne

/-- A compatible orientation supplies a perfect elimination order for
the lines. We can always eliminate outside any specified proper clique. -/
theorem outside (valid : matchesColliders G.Adj T r)
    (S K : Finset V) (cl : Clique G T K) (proper : ∃ x ∈ S, x ∉ K) :
    ∃ y ∈ S, y ∉ K ∧ Simplicial G T S y := by
  classical
  obtain ⟨x,hx,nx⟩ := proper
  obtain ⟨z,hz,top⟩ := S.exists_max_image r ⟨x,hx⟩
  have sz := highest valid top
  by_cases zk : z ∈ K
  · let N := S.filter (fun v => Line G T v z)
    have nc : Clique G T N := by
      intro u hu v hv
      obtain ⟨hs,l⟩ := Finset.mem_filter.mp hu
      obtain ⟨ht,e⟩ := Finset.mem_filter.mp hv
      exact sz u hs v ht l e
    by_cases h : ∃ w ∈ S.erase z, w ∉ N
    · obtain ⟨y,hy,yn,sy⟩ := outside valid (S.erase z) N nc h
      obtain ⟨ne,ys⟩ := Finset.mem_erase.mp hy
      have no : ¬ Line G T y z := fun l => yn (Finset.mem_filter.mpr ⟨ys,l⟩)
      refine ⟨y,ys,fun yk => no (cl y yk z zk ne),?_⟩
      intro u hu v hv uy vy
      exact sy u (Finset.mem_erase.mpr ⟨fun e => no (e ▸ uy.symm),hu⟩)
        v (Finset.mem_erase.mpr ⟨fun e => no (e ▸ vy.symm),hv⟩) uy vy
    · have all (u : V) (hu : u ∈ S) (ne : u ≠ z) : Line G T u z := by
        have m : u ∈ N := by
          by_contra no
          exact h ⟨u,Finset.mem_erase.mpr ⟨ne,hu⟩,no⟩
        exact (Finset.mem_filter.mp m).2
      refine ⟨x,hx,nx,?_⟩
      intro u hu v hv _ _ ne
      by_cases uz : u = z
      · subst u; exact (all v hv ne.symm).symm
      by_cases vz : v = z
      · subst v; exact all u hu ne
      exact sz u hu v hv (all u hu uz) (all v hv vz) ne
  · exact ⟨z,hz,zk,sz⟩
termination_by S.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hz

end CausalEconometrics.Discovery.Propagation
