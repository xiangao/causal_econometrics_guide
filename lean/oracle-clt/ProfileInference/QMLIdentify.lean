import ProfileInference.QMLSignal

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Four

/-- Parameters of the common-prior model with adoption at date three.
Variances and the intercept-impact covariance are on their natural scales. -/
structure Parameters where
  r : ℝ
  d : ℝ
  alpha : ℝ
  impact : ℝ
  va : ℝ
  vb : ℝ
  ab : ℝ
  vu : ℝ
  ve : ℝ

/-- Observable moments. The first coordinate uses the untransformed panel.
The others use Z_t(s) = Y_t − sY_{t−1} at a trial slope s. -/
structure Moments where
  baselineSlope : ℝ
  mean : ℝ → Fin 4 → ℝ
  cov : ℝ → Fin 4 → Fin 4 → ℝ

def exposure (d : ℝ) : Row := ![0,0,1,d]

def Matches (p : Parameters) (M : Moments) : Prop :=
  M.baselineSlope = p.r ∧
  (∀ i, M.mean p.r i = p.alpha + exposure p.d i * p.impact) ∧
  (∀ i j, M.cov p.r i j = p.va + (exposure p.d i + exposure p.d j)*p.ab +
    exposure p.d i * exposure p.d j * p.vb + (if i = j then p.vu else 0) +
    (if i = 3 ∧ j = 3 then p.ve else 0))

def recover (M : Moments) : Parameters :=
  let s := M.baselineSlope
  let m := M.mean s
  let C := M.cov s
  let impact := m 2 - m 0
  let d := (m 3 - m 0)/impact
  let va := C 0 1
  let ab := C 0 2 - va
  let vu := C 0 0 - va
  let vb := C 2 2 - va - 2*ab - vu
  ⟨s,d,m 0,impact,va,vb,ab,vu,C 3 3 - va - 2*d*ab - d^2*vb - vu⟩

theorem recoverAll {p : Parameters} {M : Moments} (h : Matches p M)
    (hn : p.impact ≠ 0) : recover M = p := by
  obtain ⟨hs,hm,hc⟩ := h
  have hd : (M.mean p.r 3 - M.mean p.r 0)/(M.mean p.r 2 - M.mean p.r 0) = p.d := by
    norm_num [hm,exposure,mul_div_cancel_right₀ _ hn]
  unfold recover
  simp only [hs,hd]
  norm_num [hm,hc,exposure]
  ring_nf

theorem unique {p q : Parameters} {M : Moments} (h : Matches p M)
    (k : Matches q M) (hn : p.impact ≠ 0) : p = q := by
  have e := h.1.symm.trans k.1
  have hi : p.impact = q.impact := by
    have m0 := h.2.1 0
    have m2 := h.2.1 2
    rw [e,k.2.1] at m0 m2
    norm_num [exposure] at m0 m2
    linarith
  exact (recoverAll h hn).symm.trans (recoverAll k (hi ▸ hn))

/-- An omitted baseline dependence in the intercept can change the fitted
first-period slope even if the shape of every innovation law is Gaussian. -/
theorem baselineShift (r b a x : ℝ) :
    r*x + (a+b*x) = (r+b)*x+a := by ring

end Four

end
end CausalEconometrics.EventQML
