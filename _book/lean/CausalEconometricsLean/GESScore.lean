import CausalEconometricsLean.GESGlobal

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open scoped Classical
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable [Fintype V]

noncomputable def parents (g : Graph V) (y : V) :=
  Finset.univ.filter (fun i => g i y)

theorem member : x ∈ parents g y ↔ g x y := by simp [parents]

theorem coeParents (g : Graph V) (y : V) : (↑(parents g y) : Set V) = pa g y := by
  ext i;exact member

noncomputable def score (S : Matrix V V ℝ) (n cost : ℝ) (g : Graph V) :=
  ∑ v, (-(n/2)*Real.log (regressionVariance S (parents g v) v) - cost*(parents g v).card)

omit [Fintype V] in
def graph (dag : DAG g) : SimpleGraph V where
  Adj := adj g
  symm := fun _ _ e => Or.symm e
  loopless := fun v e => by
    obtain ⟨_,ord⟩ := dag
    exact ord.noLoop v (e.elim id id)

omit [Fintype V] in
theorem ranked (o : Ordered g r) (same : Same g h) :
    matchesColliders (adj h) (trip h) r := by
  have arr (i j : V) : rankArrow (adj h) r i j ↔ g i j := by
    unfold rankArrow
    rw [← same.skel]
    exact (rankedDAGOrientation g r (fun _ _ e => o e) i j).symm
  constructor
  · intro i j e
    rcases (same.skel i j).mpr e with p|p
    · exact (o p).ne
    · exact (o p).ne'
  intro i j k
  rw [arr,arr,← same.marks,← same.skel]
  unfold trip
  tauto

theorem scoreForm (S : Matrix V V ℝ) (pos : ∀ P, 0 < covarianceMinor S P)
    (n cost : ℝ) (G : SimpleGraph V) (o : Ordered g r)
    (sk : ∀ i j, G.Adj i j ↔ adj g i j) :
    score S n cost g =
      incrementScore G r (fun P => -(n/2)*Real.log (covarianceMinor S P)) cost := by
  have e (v : V) : Finset.univ.filter (fun i => rankArrow G.Adj r i v) = parents g v := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,member,rankArrow,sk]
    exact (rankedDAGOrientation g r (fun _ _ p => o p) u v).symm
  unfold score incrementScore
  apply Finset.sum_congr rfl
  intro v _
  have absent : v ∉ parents g v := fun h => o.noLoop v (member.mp h)
  simp only [e,regressionVarianceIncrement S (parents g v) v absent (pos _) (pos _)]
  ring

theorem equivalentScore (S : Matrix V V ℝ) (pos : ∀ P, 0 < covarianceMinor S P)
    (n cost : ℝ) : Invariant (score S n cost) := by
  intro a b da db same
  obtain ⟨r,x⟩ := da
  obtain ⟨t,y⟩ := db
  let G := graph (g := b) ⟨t,y⟩
  rw [scoreForm S pos n cost G x same.symm.skel,
      scoreForm S pos n cost G y (fun _ _ => Iff.rfl)]
  exact equivalentIncrementScore G (trip b) r t (ranked x same) (ranked y (Same.refl b)) _ _

end CausalEconometrics.Discovery.GES
