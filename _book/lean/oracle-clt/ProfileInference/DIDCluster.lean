import ProfileInference.DIDInfluence

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def Stable (φ : Panel I → ℝ) := ∀ (z : Panel I) (v : I → ℝ), φ (z - fun _ => v) = φ z

theorem constantChange (w : I → ℝ) (z : Panel I) (v : I → ℝ) {c : ℕ}
    (hc : 0 < c) (t : ℕ) :
    applyRow w (z - fun _ => v) t - before (applyRow w (z - fun _ => v)) c =
      applyRow w z t - before (applyRow w z) c := by
  have e (r : ℕ) : applyRow w (z - fun _ => v) r =
      applyRow w z r - ∑ i, w i * v i := splitSeries _ _ _ _
  rw [subtractConst hc (fun r _ => e r),e,sub_sub_sub_cancel_right]

theorem stablePooled (D : Design I) (p : I → ℝ) {c t : ℕ} (hc : 0 < c) (ht : c ≤ t) :
    Stable (fun z => D.pooled p z c t) := by
  intro z v
  have e (j : ℕ) (hj : 0 < j) : D.increments p (z - fun _ => v) j = D.increments p z j :=
    constantChange _ _ _ hj j
  simp only [pooled]
  rw [constantChange _ _ _ hc,e _ (hc.trans_le ht)]
  congr 2
  exact sum_congr rfl fun j hj => by rw [e j (hc.trans_le (mem_Ico.mp hj).1)]

theorem stableAnchored (D : Design I) (p : I → ℝ) (j t : ℕ) :
    Stable (fun z => D.anchored p z j t) := by
  intro z v
  simp only [anchored,applyRow,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

def masked (m : I → ℝ) (r : Panel I) : Panel I := fun t i => m i * r t i

/-- A residual restricted to one cluster is the response whose
normal equations give that cluster's coefficient contribution. -/
theorem clusterNormal (D : Design I) (r : Panel I) (m : I → ℝ) (L : D.Fit) :
    L.Optimal (masked m r) ↔ ∀ Z : D.Fit,
      pair D.N Z.pred L.pred = ∑ t ∈ range D.N, ∑ i, m i * Z.pred t i * r t i := by
  rw [Fit.optimalIff]
  apply forall_congr'
  intro Z
  simp only [pair,applyRow,Pi.sub_apply,masked,mul_sub,sum_sub_distrib,sub_eq_zero]
  rw [eq_comm]
  simp only [mul_assoc,mul_left_comm]

theorem response (h : F.Optimal y) {L : D.Fit} {r : Panel I} (k : L.Optimal r) (a : ℝ) :
    (F.along L a).Optimal (y + a • r) := by
  rw [Fit.optimalIff,Fit.predAlong]
  intro Z
  rw [show y + a • r - (F.pred + a • L.pred) = y-F.pred + a • (r-L.pred) by
    rw [smul_sub]; abel]
  have e := Fit.normal h Z
  have f := Fit.normal k Z
  simp only [pair,applyRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    mul_left_comm _ a,sum_add_distrib,← mul_sum] at e f ⊢
  rw [e,f,mul_zero,add_zero]

omit [Fintype I] in
theorem sameCluster (F : D.Fit) (y : Panel I) (m : I → ℝ)
    {φ : Panel I → ℝ} (s : Stable φ) :
    φ (masked m (y - (F.toUnit y).pred)) = φ (masked m (y-F.pred)) := by
  rw [unitResidual]
  rw [show masked m ((y-F.pred) - fun _ => level D.N (y-F.pred)) =
    masked m (y-F.pred) - fun _ i => m i * level D.N (y-F.pred) i by
      ext; simp [masked,mul_sub]]
  exact s _ _

def sandwich {G : Type} [Fintype G] (m : G → I → ℝ)
    (φ ψ : Panel I → ℝ) (r : Panel I) := ∑ g, φ (masked (m g) r) * ψ (masked (m g) r)

omit [Fintype I] in
theorem sameCovariance {G : Type} [Fintype G] (m : G → I → ℝ) (F : D.Fit) (y : Panel I)
    {φ ψ : Panel I → ℝ} (a : Stable φ) (b : Stable ψ) :
    sandwich m φ ψ (y - (F.toUnit y).pred) = sandwich m φ ψ (y-F.pred) :=
  sum_congr rfl fun g _ => by rw [sameCluster F y _ a,sameCluster F y _ b]

omit [Fintype I] in
theorem stableAggregate {K : Type} [Fintype K] (w : K → ℝ)
    {φ : K → Panel I → ℝ} (h : ∀ k, Stable (φ k)) :
    Stable (fun z => ∑ k, w k * φ k z) :=
  fun z v => sum_congr rfl fun k _ => by rw [h k z v]

end Design

end
end CausalEconometrics.ETWFE
