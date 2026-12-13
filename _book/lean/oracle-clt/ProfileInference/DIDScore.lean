import ProfileInference.DIDPanel

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

variable {I : Type}

def only (g : I → ℕ) (keep : ℕ → Bool) (w : I → ℝ) (i : I) :=
  if keep (g i) then w i else 0

theorem Within.only {g : I → ℕ} {x w : I → ℝ} (h : Within g x w) (keep : ℕ → Bool) :
    Within g x (ETWFE.only g keep w) := by
  intro c
  by_cases hk : keep c = true
  · obtain ⟨a,b,k⟩ := h c
    exact ⟨a,b,fun i e => by simp [ETWFE.only,e,hk,k i e]⟩
  exact ⟨0,0,fun i e => by simp [ETWFE.only,e,hk]⟩

theorem Within.neg {g : I → ℕ} {x w : I → ℝ} (h : Within g x w) :
    Within g x (-w) := by simpa using ((affineZero x).within g).addScale h (-1)

namespace Design
variable (D : Design I)

def reference (t : ℕ) (w : I → ℝ) := only D.g (fun c => D.ref c t) w
def free (t : ℕ) (w : I → ℝ) := only D.g (fun c => !D.ref c t) w

def rowDirection (w : I → ℝ) (h : Within D.g D.x w) : D.Fit where
  a := w
  b := 0
  d t := D.free t (-w)
  intercept _ := h
  time _ := affineZero _
  cell _ := h.neg.only _
  zero t i e := by simp [free,only,e]

def timeDirection (j : ℕ) (w : I → ℝ) (h : Affine D.x w) : D.Fit where
  a := 0
  b t := if t = j then w else 0
  d t := if t = j then D.free t (-w) else 0
  intercept _ := (affineZero _).within _
  time t := by split; exact h; exact affineZero _
  cell t := by split; exact (h.within _).neg.only _; exact (affineZero _).within _
  zero t i e := by simp [free,only,e,ite_apply]

def cellDirection (j : ℕ) (w : I → ℝ) (h : Within D.g D.x w) : D.Fit where
  a := 0
  b := 0
  d t := if t = j then D.free t w else 0
  intercept _ := (affineZero _).within _
  time _ := affineZero _
  cell t := by split; exact h.only _; exact (affineZero _).within _
  zero t i e := by simp [free,only,e,ite_apply]

variable [Fintype I] {D} {y : Panel I} {F : D.Fit}

theorem rowScore (h : F.Optimal y) {w : I → ℝ} (hw : Within D.g D.x w) :
    ∑ t ∈ range D.N, applyRow (D.reference t w) (y-F.pred) t = 0 := by
  have e : (D.rowDirection w hw).pred = fun t => D.reference t w := by
    ext t i
    cases a : D.ref (D.g i) t <;> simp [Fit.pred,rowDirection,reference,free,only,a]
  have k := Fit.normal h (D.rowDirection w hw)
  rw [e] at k
  exact k

theorem spike (r : Panel I) (w : I → ℝ) {j N : ℕ} (hj : j < N) :
    pair N (fun t => if t = j then w else 0) r = applyRow w r j := by
  unfold pair
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  intro t _ ht
  simp [ht,applyRow]

theorem timeScore (h : F.Optimal y) {w : I → ℝ} (hw : Affine D.x w)
    {j : ℕ} (hj : j < D.N) :
    applyRow (D.reference j w) (y-F.pred) j = 0 := by
  have e : (D.timeDirection j w hw).pred =
      fun t => if t = j then D.reference j w else 0 := by
    ext t i
    by_cases a : t = j
    · subst t
      cases b : D.ref (D.g i) j <;> simp [Fit.pred,timeDirection,reference,free,only,b]
    simp [Fit.pred,timeDirection,a]
  have k := Fit.normal h (D.timeDirection j w hw)
  rwa [e,spike _ _ hj] at k

theorem cellScore (h : F.Optimal y) {w : I → ℝ} (hw : Within D.g D.x w)
    {j : ℕ} (hj : j < D.N) : applyRow (D.free j w) (y-F.pred) j = 0 := by
  have e : (D.cellDirection j w hw).pred =
      fun t => if t = j then D.free j w else 0 := by
    ext t i
    by_cases a : t = j <;> simp [Fit.pred,cellDirection,a]
  have k := Fit.normal h (D.cellDirection j w hw)
  rwa [e,spike _ _ hj] at k

end Design

end
end CausalEconometrics.ETWFE
