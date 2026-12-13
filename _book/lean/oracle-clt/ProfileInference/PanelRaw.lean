import ProfileInference.PanelSymmetry

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

theorem positiveMean {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {g : Z → ℝ}
    (int : Integrable g μ) (pos : ∀ᵐ z ∂μ, 0 < g z) : 0 < ∫ z, g z ∂μ := by
  have nn : 0 ≤ᵐ[μ] g := pos.mono fun _ h => h.le
  apply (integral_pos_iff_support_of_nonneg_ae nn int).mpr
  have full : Function.support g =ᵐ[μ] Set.univ := by
    filter_upwards [pos] with z hz
    simp [Function.mem_support,hz.ne']
  rw [measure_congr full]
  simp

def alpha (f : Firm) := 3/2*f.2
def mirror := Prod.map (id : ℝ → ℝ) (fun a : ℝ => -a)

/-- At fixed observed covariate, ν is the remaining law of the latent
covariate. Independence leaves the firm intercept Gaussian. -/
abbrev givenX (ν : Measure ℝ) := ν.prod normal

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def share := ∫ f, propensity f ∂givenX ν
def selection := ∫ f, alpha f * propensity f ∂givenX ν

theorem probInt : Integrable propensity (givenX ν) := by
  have h : Continuous propensity := by unfold propensity; fun_prop
  apply (integrable_const (1:ℝ)).mono' h.measurable.aestronglyMeasurable
  filter_upwards with f
  rw [Real.norm_eq_abs,propensity,abs_of_pos (Real.sigmoid_pos _)]
  exact (Real.sigmoid_lt_one _).le

theorem shareBounds : 0 < share ν ∧ share ν < 1 := by
  refine ⟨positiveMean (probInt ν) (Eventually.of_forall fun _ => Real.sigmoid_pos _),?_⟩
  have e := positiveMean ((integrable_const (1:ℝ)).sub (probInt ν))
    (Eventually.of_forall fun f => sub_pos.mpr (Real.sigmoid_lt_one _))
  erw [integral_sub (integrable_const _) (probInt ν)] at e
  simpa [share] using e

theorem alphaInt : Integrable alpha (givenX ν) :=
  ((IsGaussian.integrable_id (μ := normal)).comp_snd ν).const_mul _

theorem alphaMean : (∫ f, alpha f ∂givenX ν) = 0 := by
  unfold alpha givenX normal
  rw [integral_const_mul,integral_fun_snd (fun a : ℝ => a),integral_id_gaussianReal]
  simp

theorem selectionInt : Integrable (fun f => alpha f * propensity f) (givenX ν) := by
  apply (alphaInt ν).mul_bdd (c := 1) (probInt ν).aestronglyMeasurable
  filter_upwards with f
  rw [Real.norm_eq_abs,propensity,abs_of_pos (Real.sigmoid_pos _)]
  exact (Real.sigmoid_lt_one _).le

theorem mirrorGap (f : Firm) (ne : f.2 ≠ 0) :
    0 < alpha f*propensity f + alpha (mirror f)*propensity (mirror f) := by
  have e : alpha (mirror f) = -alpha f := by simp [alpha,mirror]
  rw [e,neg_mul,← sub_eq_add_neg,← mul_sub]
  rcases lt_or_gt_of_ne ne with h|h
  · apply mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) h)
    apply sub_neg.mpr
    apply Real.sigmoid_strictMono
    simp [mirror]
    linarith
  apply mul_pos (mul_pos (by norm_num) h)
  apply sub_pos.mpr
  apply Real.sigmoid_strictMono
  simp [mirror]
  linarith

theorem selectionPos : 0 < selection ν := by
  have flipLaw : MeasurePreserving mirror (givenX ν) (givenX ν) :=
    (MeasurePreserving.id ν).prod normalNeg
  have full : ∀ᵐ a ∂normal, a ≠ 0 := by
    have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
    simp [ae_iff]
  have ne : ∀ᵐ f ∂givenX ν, f.2 ≠ 0 :=
    measurePreserving_snd.quasiMeasurePreserving.ae full
  let g := fun f => alpha f*propensity f
  have i : Integrable g (givenX ν) := selectionInt ν
  have j := flipLaw.integrable_comp_of_integrable i
  have h := positiveMean (i.add j) (ne.mono fun f hf => mirrorGap f hf)
  have eq := flipLaw.integral_comp (MeasurableEmbedding.id.prodMap normalNegEmbedding) g
  erw [integral_add i j,eq] at h
  change 0 < selection ν + selection ν at h
  linarith

end
end CausalEconometrics.Panel
