import ProfileInference.DIDContrast

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

variable {I : Type}

structure Local (g : I → ℕ) (x : I → ℝ) (c : ℕ) (p : I → ℝ) : Prop where
  within : Within g x p
  supported : ∀ i, p i ≠ 0 → g i = c

variable [Fintype I]

theorem localShare (g : I → ℕ) (x : I → ℝ) (c : ℕ) : Local g x c (share g c) := by
  constructor
  · exact (Affine.within (x := x) (f := fun _ => 1 / ((pool g
      (fun j => decide (j = c))).card : ℝ)) ⟨1 / ((pool g (fun j => decide (j = c))).card : ℝ),0,by simp⟩ g).only _
  intro i h
  by_contra e
  exact h (by simp [share,only,e])

namespace Design
variable {D : Design I} {F : D.Fit} {y : Panel I} {p : I → ℝ} {c : ℕ}

omit [Fintype I] in
theorem localReference (l : Local D.g D.x c p) (j : ℕ) :
    D.reference j p = if D.ref c j then p else 0 := by
  ext i
  by_cases k : p i = 0
  · simp [reference,only,ite_apply,k]
  simp [reference,only,l.supported i k,ite_apply]

theorem freeFit (h : F.Optimal y) (l : Local D.g D.x c p) {t : ℕ}
    (ht : t < D.N) (k : D.ref c t = false) :
    applyRow p y t = (∑ i, p i * F.a i) + applyRow p F.b t + applyRow p F.d t := by
  have e : D.free t p = p := by
    ext i
    by_cases a : p i = 0
    · simp [free,only,a]
    simp [free,only,l.supported i a,k]
  have z := cellScore h l.within ht
  rw [e,splitSeries,sub_eq_zero] at z
  rw [z]
  simp only [applyRow,Fit.pred,mul_add,sum_add_distrib]

theorem prefixBase (h : F.Optimal y) (m : D.Prefix) (l : Local D.g D.x c p)
    (hc : 0 < c) (hn : c ≤ D.N) :
    before (applyRow p y) c = before (applyRow p F.b) c + ∑ i, p i*F.a i := by
  have z := rowScore h l.within
  simp_rw [localReference l,m c] at z
  have e : ∑ j ∈ range c, applyRow p (y-F.pred) j = 0 := by
    have small := sum_subset (s₁ := range c) (s₂ := range D.N) (range_mono hn)
      (f := fun j => applyRow (if decide (j<c) then p else 0) (y-F.pred) j)
      (fun j _ hj => by simp [show ¬j<c from fun a => hj (mem_range.mpr a),applyRow])
    rw [← small] at z
    exact (sum_congr rfl (fun j hj => by simp [mem_range.mp hj])).trans z
  have eq : before (applyRow p y) c = before (applyRow p F.pred) c := by
    simp_rw [splitSeries,sum_sub_distrib] at e
    rw [before,before,sub_eq_zero.mp e]
  rw [eq,← sub_neg_eq_add]
  apply subtractConst hc
  intro j hj
  rw [sub_neg_eq_add,add_comm]
  exact fitOnReference (fun _ _ => rfl) _ (fun i hi => by rw [l.supported i hi,m]; simp [hj])

theorem prefixCell (h : F.Optimal y) (m : D.Prefix) (l : Local D.g D.x c p)
    {t : ℕ} (hc : 0 < c) (ht : c ≤ t) (hn : t < D.N) :
    applyRow p F.d t = applyRow p y t - before (applyRow p y) c -
      (applyRow p F.b t - before (applyRow p F.b) c) := by
  rw [freeFit h l hn (by rw [m]; simp [not_lt.mpr ht]),prefixBase h m l hc (by omega)]
  ring

theorem anchorBase (h : F.Optimal y) (m : D.Anchor) (l : Local D.g D.x (c+1) p)
    (hc : c+1 < D.N) :
    applyRow p y c = (∑ i, p i*F.a i) + applyRow p F.b c := by
  have z := rowScore h l.within
  simp_rw [localReference l,m (c+1)] at z
  rw [sum_eq_single_of_mem c (mem_range.mpr (by omega))] at z
  · simp only [or_true,decide_true,ite_true,splitSeries,sub_eq_zero] at z
    rw [z]
    exact fitOnReference (fun _ _ => rfl) _ (fun i hi => by rw [l.supported i hi,m]; simp)
  intro j _ hj
  simp [hc.ne,hj,applyRow]

theorem anchorCell (h : F.Optimal y) (m : D.Anchor) (l : Local D.g D.x (c+1) p)
    {t : ℕ} (hc : c+1 < D.N) (ht : t ≠ c) (hn : t < D.N) :
    applyRow p F.d t = applyRow p y t - applyRow p y c -
      (applyRow p F.b t - applyRow p F.b c) := by
  rw [freeFit h l hn (by rw [m]; simp [hc.ne,ht]),anchorBase h m l hc]
  ring

end Design

end
end CausalEconometrics.ETWFE
