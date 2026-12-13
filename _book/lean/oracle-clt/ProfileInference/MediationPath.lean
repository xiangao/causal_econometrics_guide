import ProfileInference.MediationRemainder
import ProfileInference.MediationContaminate

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]
/-- Derivative of the product distribution, without dividing by any
outcome mean. The chapter has deterministic outcomes in some cells. -/
theorem differential {q : ℝ → Z → ℝ} {t : ℝ → M → ℝ} {b : ℝ → Z → M → ℝ}
    {dq : Z → ℝ} {dt : M → ℝ} {db : Z → M → ℝ}
    (hq : ∀ z, HasDerivAt (fun e => q e z) (dq z) 0)
    (ht : ∀ i, HasDerivAt (fun e => t e i) (dt i) 0)
    (hb : ∀ z i, HasDerivAt (fun e => b e z i) (db z i) 0) :
    HasDerivAt (fun e => mix (q e) (t e) (b e))
      (mix dq (t 0) (b 0) + mix (q 0) dt (b 0) + mix (q 0) (t 0) db) 0 := by
  unfold mix
  simp only [← sum_add_distrib]
  apply HasDerivAt.fun_sum; intro z _
  apply HasDerivAt.fun_sum; intro i _
  convert ((hq z).mul (ht i)).mul (hb z i) using 1
  simp only [Pi.mul_apply]
  ring

variable [DecidableEq Z] [DecidableEq M]

structure Stratum (Z M : Type) where
  mass : ℝ
  ga : ℝ
  gc : ℝ
  q : Z → ℝ
  t : M → ℝ
  j : Z → M → ℝ
  b : Z → M → ℝ
  baseline : mass ≠ 0
  arm : ga ≠ 0
  source : gc ≠ 0
  support : ∀ z i, j z i ≠ 0

namespace Stratum
variable (s : Stratum Z M) (d a c : ℝ) (x : Z) (m : M) (y : ℝ)

def target := mix s.q s.t s.b

def transport (x : Z) (m : M) := s.q x * s.t m / s.j x m

/-- d indicates this baseline stratum, a and c the two treatment events. -/
def path (e : ℝ) :=
  mix (fun z => shift (s.mass*s.ga) (d*a) (s.q z) (hit z x) e)
    (fun i => shift (s.mass*s.gc) (d*c) (s.t i) (hit i m) e)
    (fun z i => shift (s.mass*s.ga*s.j z i) (d*a*hit z x*hit i m) (s.b z i) y e)

def correction :=
  a/s.ga * (u s.t s.b x - s.target) +
  c/s.gc * (pseudo s.q s.b m - s.target) +
  a/s.ga * s.transport x m * (y-s.b x m)

theorem start : s.path d a c x m y 0 = s.target := by
  have ha := mul_ne_zero s.baseline s.arm
  have hc := mul_ne_zero s.baseline s.source
  simp only [path,shiftZero ha,shiftZero hc,
    shiftZero (mul_ne_zero ha (s.support _ _)),target]

theorem cell :
    mix s.q s.t (fun z i =>
      d*a*hit z x*hit i m/(s.mass*s.ga*s.j z i)*(y-s.b z i)) =
    d/s.mass*(a/s.ga*s.transport x m*(y-s.b x m)) := by
  unfold mix
  rw [sum_eq_single x]
  · rw [sum_eq_single m]
    · simp only [hit,ite_true,transport]
      ring
    · intro i _ hi; simp [hit,hi]
    · simp
  · intro z _ hz; simp [hit,hz]
  · simp

theorem slope : HasDerivAt (s.path d a c x m y)
    (d/s.mass * s.correction a c x m y) 0 := by
  have ha := mul_ne_zero s.baseline s.arm
  have hc := mul_ne_zero s.baseline s.source
  have e := differential
    (q := fun e z => shift (s.mass*s.ga) (d*a) (s.q z) (hit z x) e)
    (t := fun e i => shift (s.mass*s.gc) (d*c) (s.t i) (hit i m) e)
    (b := fun e z i => shift (s.mass*s.ga*s.j z i) (d*a*hit z x*hit i m) (s.b z i) y e)
    (fun z => shiftDeriv ha _ _ _) (fun i => shiftDeriv hc _ _ _)
    (fun z i => shiftDeriv (mul_ne_zero ha (s.support z i)) _ _ _)
  simp only [shiftZero ha,shiftZero hc,shiftZero (mul_ne_zero ha (s.support _ _))] at e
  rw [s.cell,byZ _ s.t s.b,byM s.q _ s.b,eventSum,eventSum,
    ← byZ,← byM] at e
  convert e using 1
  · rfl
  unfold correction target
  ring

end Stratum
end Intervention

end
end CausalEconometrics.Mediation
