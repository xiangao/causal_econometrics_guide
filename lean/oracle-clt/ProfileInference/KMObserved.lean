import ProfileInference.KMEvent

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {T C : Measure ℝ}
  {X Y W : Z → ℝ} {τ : ℝ}

def observed (C : Measure ℝ) (τ : ℝ) (X Y W : Z → ℝ) (z : Z) :=
  W z * reward C τ (X z,Y z)

omit [MeasurableSpace Z] in
theorem rowMark (C : Measure ℝ) (τ : ℝ) (X Y W : Z → ℝ) (u : ℕ → Z) :
    (weighted (fun i => exitTime X Y (u i)) (fun i => status X Y (u i))
      (fun i => W (u i))).mark (follow C τ) = fun i => observed C τ X Y W (u i) := by
  funext i
  by_cases p : X (u i) ≤ Y (u i)
  · simp [Rows.mark,Rows.loss,weighted,status,exitTime,observed,reward,p,
      div_eq_mul_inv]
  simp [Rows.mark,Rows.loss,weighted,status,observed,reward,p]

namespace Model

variable [IsProbabilityMeasure C]

theorem observedMeas (h : Model P T C X Y W) : Measurable (observed C τ X Y W) :=
  h.weight.mul (rewardMeas.comp (h.time.prodMk h.censor))

theorem observedInt (h : Model P T C X Y W) (p : 0 < pre C τ) :
    Integrable (observed C τ X Y W) P := by
  apply h.int.mul_bdd (c := 1/pre C τ)
    (rewardMeas.comp (h.time.prodMk h.censor)).aestronglyMeasurable
  filter_upwards with z
  exact (Real.norm_of_nonneg (rewardBound p (X z,Y z)).1).le.trans (rewardBound p _).2

theorem observedLaw [IsProbabilityMeasure T] (h : Model P T C X Y W) (p : 0 < pre C τ)
    {t : ℝ} (ht : t ≤ τ) (b : Bool) :
    law P (exitTime X Y) (observed C τ X Y W) t b = F T t b := by
  rw [← eventMoment p t ht b,law,law,
    ← h.average _ (markMeas (measurable_fst.min measurable_snd) rewardMeas _ _)]
  apply integral_congr_ae
  filter_upwards with z
  unfold exitTime observed
  cases b <;> simp [count,mul_ite]

end Model

end
end CausalEconometrics.KM
