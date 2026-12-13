import ProfileInference.MediationPath

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]
variable [DecidableEq Z] [DecidableEq M]
  {W : Type} [Fintype W] [DecidableEq W]
  (s : W → Stratum Z M) (w : W) (a c : ℝ) (x : Z) (m : M) (y : ℝ)

def parameter := ∑ i, (s i).mass * (s i).target

def contaminated (e : ℝ) :=
  ∑ i, ((1-e)*(s i).mass + e*hit i w) * (s i).path (hit i w) a c x m y e

def influence :=
  (s w).target - parameter s + (s w).correction a c x m y

theorem weightedSlope (r : Stratum Z M) (d : ℝ) :
    HasDerivAt (fun e => ((1-e)*r.mass + e*d) * r.path d a c x m y e)
      (d*(r.target+r.correction a c x m y) - r.mass*r.target) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have h := (((t.const_sub 1).mul_const r.mass).add (t.mul_const d)).mul
    (r.slope d a c x m y)
  convert h using 1
  simp [Pi.add_apply,r.start]
  have := r.baseline
  field_simp
  ring

/-- Derivative of the full intervention functional along contamination
by a record (w,A,x,m,y), with a and c the two arm indicators. -/
theorem gradient :
    HasDerivAt (contaminated s w a c x m y) (influence s w a c x m y) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ =>
    weightedSlope a c x m y (s i) (hit i w))
  simp only [sum_sub_distrib,hit,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  convert h using 1
  · rfl
  unfold influence parameter
  ring

/-- Both contrasts use the same record. In particular, the control
outcome and control mediator use the same indicator 1-a. -/
theorem direct (r : W → Stratum Z M) :
    HasDerivAt (fun e => contaminated s w a (1-a) x m y e -
      contaminated r w (1-a) (1-a) x m y e)
      (influence s w a (1-a) x m y - influence r w (1-a) (1-a) x m y) 0 :=
  (gradient s w a (1-a) x m y).sub (gradient r w (1-a) (1-a) x m y)

end Intervention

end
end CausalEconometrics.Mediation
