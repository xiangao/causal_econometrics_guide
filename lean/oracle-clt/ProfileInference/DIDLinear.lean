import ProfileInference.DIDRestriction

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}
variable {μ τ : Panel I}

theorem pooledMean (M : D.Trends μ τ) {c t : ℕ} (hc : 0 < c)
    (ht : c ≤ t) (hn : t < D.N) (mem : ∃ i, D.g i = c)
    (ok : ∀ j, c ≤ j → j ≤ t → D.overlap (share D.g c) (eligible j)) :
    D.pooled (share D.g c) μ c t = applyRow (share D.g c) τ t := by
  let p := share D.g c
  have pre (j : ℕ) (hj : j < c) : applyRow p μ j =
      applyRow p M.b j - (-(∑ i, p i*M.a i)) := by
    apply untreatedRow M (fun _ _ => rfl) (by omega)
    intro i hi
    rwa [(localShare D.g D.x c).supported i hi]
  have e (j : ℕ) (a : c ≤ j) (b : j ≤ t) :
      D.increments p μ j = changeFrom (applyRow p M.b) j :=
    untreatedIncrement M (shareMass mem) (by omega) (by omega) (ok j a b)
  have k : D.increments p μ t + ∑ j ∈ Ico c t, D.increments p μ j / (j+1 : ℝ) =
      applyRow p M.b t - before (applyRow p M.b) c := by
    rw [path _ hc ht,e t ht le_rfl]
    congr 1
    exact sum_congr rfl fun j hj => by rw [e j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le]
  rw [pooled,k,modelRow M _ hn,subtractConst hc pre]
  unfold p
  ring

theorem anchoredMean (M : D.Trends μ τ) {j t : ℕ} (hc : j+1 < D.N)
    (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : D.overlap (share D.g (j+1)) (fun a => decide (a = D.N))) :
    D.anchored (share D.g (j+1)) μ j t = applyRow (share D.g (j+1)) τ t := by
  let p := share D.g (j+1)
  let q := D.never (D.slopes p (fun a => decide (a = D.N)))
  have bal : matchesX D.x p q := leverMatches (shareMass mem) ok.1 ok.2
  have pre : applyRow p μ j = applyRow p M.b j - (-(∑ i, p i*M.a i)) := by
    apply untreatedRow M (fun _ _ => rfl) (by omega)
    intro i hi
    rw [(localShare D.g D.x (j+1)).supported i hi]
    omega
  have e (r : ℕ) (hr : r < D.N) : applyRow q μ r =
      applyRow p M.b r - (-(∑ i, q i*M.a i)) := by
    apply untreatedRow M bal hr
    intro i hi
    by_cases a : D.g i = D.N
    · rwa [a]
    exact False.elim (hi (by simp [q,never,only,a]))
  change applyRow p μ t - applyRow p μ j - (applyRow q μ t - applyRow q μ j) = applyRow p τ t
  rw [pre,e t hn,e j (by omega),modelRow M p hn]
  ring

theorem pooledError (h : F.Optimal y) (m : D.Prefix) (M : D.Trends μ τ)
    {c t : ℕ} (hc : 0 < c) (ht : c ≤ t) (hn : t < D.N) (mem : ∃ i, D.g i = c)
    (ok : ∀ j, c ≤ j → j ≤ t → D.overlap (share D.g c) (eligible j)) :
    applyRow (share D.g c) F.d t - applyRow (share D.g c) τ t =
      D.pooled (share D.g c) (y-μ) c t := by
  rw [notYetFit h m hc ht hn mem ok,← pooledMean M hc ht hn mem ok]
  have e (w : I → ℝ) : applyRow w (y-μ) = fun j => applyRow w y j - applyRow w μ j :=
    funext (splitSeries w y μ)
  simp only [pooled,increments,changeFrom,e,subtractSeries,sub_sub_sub_comm
    (applyRow _ y _) (applyRow _ μ _) (before _ _) (before _ _),sub_div,sum_sub_distrib]
  ring

theorem anchoredError (h : F.Optimal y) (m : D.Anchor) (M : D.Trends μ τ)
    {j t : ℕ} (hc : j+1 < D.N) (ht : t ≠ j) (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : D.overlap (share D.g (j+1)) (fun a => decide (a = D.N))) :
    applyRow (share D.g (j+1)) F.d t - applyRow (share D.g (j+1)) τ t =
      D.anchored (share D.g (j+1)) (y-μ) j t := by
  rw [neverFit h m hc ht hn mem ok,← anchoredMean M hc hn mem ok]
  simp only [anchored,splitSeries]
  ring

end Design

end
end CausalEconometrics.ETWFE
