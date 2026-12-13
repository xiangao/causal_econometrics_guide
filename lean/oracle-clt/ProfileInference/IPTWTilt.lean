import OracleCLT
import ProfileInference.IPTWSelection

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

variable (a b : ℝ) {q c : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [(μ.prod ν).IsOpenPosMeasure]

def signal (z : ℝ × ℝ) := 3/4*z.1 + 1/2*z.2

/-- Independent, centered shocks with full support. The coordinates
are oriented toward the path (both signs reversed for never). -/
theorem positiveTilt (hq : 0 < q) (hc : 0 < c)
    (ix : Integrable id μ) (iv : Integrable id ν)
    (mx : (∫ x, x ∂μ) = 0) (mv : (∫ v, v ∂ν) = 0) :
    0 < ∫ z, r a b q c z.1 z.2 * signal z ∂μ.prod ν := by
  let f := r a b q c
  have d (x y : ℝ × ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) :
      Continuous (fun z => f (x z) (y z)) := by
    unfold f r keep prob
    fun_prop
  have l (x y : ℝ) : ‖f x y‖ ≤ 1 := by
    have e := bounds hq (probPos a b x y) hc
    unfold f r
    rw [Real.norm_of_nonneg e.1.le]
    exact e.2
  let A := fun z : ℝ × ℝ => f z.1 z.2 * signal z
  let B := fun z : ℝ × ℝ => (3/4*z.1) * f 0 z.2
  let C := fun z : ℝ × ℝ => f z.1 0 * (1/2*z.2)
  have ia : Integrable A (μ.prod ν) := by
    have si : Integrable signal (μ.prod ν) :=
      ((ix.comp_fst ν).const_mul _).add ((iv.comp_snd μ).const_mul _)
    exact si.bdd_mul (d _ _ continuous_fst continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => l z.1 z.2)
  have ib : Integrable B (μ.prod ν) :=
    ((ix.comp_fst ν).const_mul (3/4:ℝ)).mul_bdd
      (d _ _ (continuous_const (y := 0)) continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => l 0 z.2)
  have ic : Integrable C (μ.prod ν) :=
    ((iv.comp_snd μ).const_mul (1/2:ℝ)).bdd_mul
      (d _ _ continuous_fst (continuous_const (y := 0))).aestronglyMeasurable
      (Eventually.of_forall fun z => l z.1 0)
  have eb : (∫ z, B z ∂μ.prod ν) = 0 := by
    unfold B
    rw [integral_prod_mul (fun x => 3/4*x) (f 0),integral_const_mul,mx]
    ring
  have ec : (∫ z, C z ∂μ.prod ν) = 0 := by
    unfold C
    rw [integral_prod_mul (fun x => f x 0) (fun v => 1/2*v),integral_const_mul,mv]
    ring
  have e : centered a b q c = A-B-C := by
    ext z
    simp only [centered,A,B,C,f,signal,Pi.sub_apply]
    ring
  have cont : Continuous (centered a b q c) := by
    unfold centered r keep prob
    fun_prop
  obtain ⟨z,hz⟩ := active a b q c hq hc
  have p := integral_pos_of_integrable_nonneg_ne_zero cont
    (show Integrable (centered a b q c) (μ.prod ν) by rw [e]; exact (ia.sub ib).sub ic)
    (signed a b q c hq hc) hz.ne'
  rw [e,integral_sub' (ia.sub ib) ic,integral_sub' ia ib,eb,ec,sub_zero,sub_zero] at p
  exact p

end
end CausalEconometrics.IPTW
