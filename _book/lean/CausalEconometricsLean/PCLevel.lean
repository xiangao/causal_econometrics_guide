import CausalEconometricsLean.PCOrder

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable {G : SimpleGraph V} {T : V → V → V → Prop} {r : V → ℕ}
  {a b c : V}
variable [Fintype V]

/-- One plus the largest original rank of any derived parent, or zero
for an empty parent set. This number is constant on each line component. -/
noncomputable def level (G : SimpleGraph V) (T : V → V → V → Prop) (r : V → ℕ) (x : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => Arrow G T u x)).sup (fun u => r u+1)

theorem sameLevel (valid : matchesColliders G.Adj T r) (ab : Line G T a b) :
    level G T r a = level G T r b := by
  classical
  have e : (fun x => Arrow G T x a) = (fun x => Arrow G T x b) :=
    funext fun _ => propext ⟨fun h => propagate valid h ab,fun h => propagate valid h ab.symm⟩
  unfold level
  simp only [e]

theorem levelLt (valid : matchesColliders G.Adj T r) (ab : Arrow G T a b) :
    level G T r a < level G T r b := by
  classical
  have h : level G T r a ≤ r a := by
    apply Finset.sup_le
    intro v hv
    exact (sound valid (Finset.mem_filter.mp hv).2).2
  exact (Nat.succ_le_succ h).trans
    (Finset.le_sup (f := fun u => r u+1) (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ab⟩))

noncomputable def order (G : SimpleGraph V) (T : V → V → V → Prop) (r p : V → ℕ) (x : V) :=
  level G T r x * (Fintype.card V+1) + p x

theorem alongArrow (valid : matchesColliders G.Adj T r) {p : V → ℕ}
    (hp : ∀ x, p x ≤ Fintype.card V) (ab : Arrow G T a b) :
    rankArrow G.Adj (order G T r p) a b := by
  have h := Nat.mul_le_mul_right (Fintype.card V+1) (Nat.succ_le_of_lt (levelLt valid ab))
  rw [Nat.succ_mul] at h
  have e := hp a
  refine ⟨(sound valid ab).1,?_⟩
  unfold order
  omega

theorem alongLine (valid : matchesColliders G.Adj T r) (p : V → ℕ) (ab : Line G T a b) :
    order G T r p a < order G T r p b ↔ p a < p b := by
  simp only [order,sameLevel valid ab,add_lt_add_iff_left]

end CausalEconometrics.Discovery.Propagation
