import ProfileInference.DoseWindow

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

namespace Study

def meanSlope (M : Study Ω) (B : ℝ × Ω → ℝ) (g : ℝ) := ∫ u, B (g,u) ∂M.K g

structure Linear (M : Study Ω) (μ : Measure ℝ) (B : ℝ × Ω → ℝ) : Prop where
  int : Integrable B (μ ⊗ₘ M.K)
  response : ∀ᵐ z ∂μ ⊗ₘ M.K, ∀ d : ℝ, M.post d z = M.post 0 z + d * B z

variable {B : ℝ × Ω → ℝ}

theorem Linear.slopes (l : M.Linear μ B) (h : M.Regular μ) :
    ∀ᵐ g ∂μ, ∀ d : ℝ, M.att d g = d * M.meanSlope B g := by
  have iz := ((Measure.integrable_compProd_iff
    (h.fixed 0).aestronglyMeasurable).mp (h.fixed 0)).1
  have ib := ((Measure.integrable_compProd_iff
    l.int.aestronglyMeasurable).mp l.int).1
  filter_upwards [Measure.ae_ae_of_ae_compProd l.response,iz,ib] with g hg hz hb
  intro d
  have e : M.path d g = M.path 0 g + d * M.meanSlope B g := by
    unfold path meanSlope
    rw [← integral_const_mul,← integral_add hz (hb.const_mul d)]
    apply integral_congr_ae
    filter_upwards [hg] with u hu
    unfold change
    rw [hu d]; ring
  rw [att,e,add_sub_cancel_left]

theorem Linear.average (l : M.Linear μ B) (h : M.Regular μ) (d : ℝ) :
    M.ate μ d = d * treated μ (M.meanSlope B) := by
  have e : M.att d =ᵐ[μ] fun g => d * M.meanSlope B g :=
    (l.slopes h).mono fun _ hg => hg d
  rw [ate,treated,integral_congr_ae (ae_restrict_of_ae e),integral_const_mul,
    treated,mul_div_assoc]

theorem Regular.strongIff (h : M.Regular μ) (s : Design μ) (pt : M.parallel μ) :
    M.strong μ ↔ M.ate μ =ᵐ[μ.restrict pos] M.diagonal := by
  refine ⟨h.strongID s pt,fun e => ?_⟩
  filter_upwards [e,ae_restrict_of_ae (h.ordinary s pt)] with d a b
  rw [h.atePath s pt,b] at a
  exact (sub_left_inj.mp a).symm

theorem Linear.strongIff (l : M.Linear μ B) (h : M.Regular μ) (s : Design μ)
    (pt : M.parallel μ) :
    M.strong μ ↔ ∀ᵐ g ∂μ.restrict pos, M.meanSlope B g = treated μ (M.meanSlope B) := by
  rw [h.strongIff s pt]
  constructor
  · intro e
    filter_upwards [e,ae_restrict_of_ae (l.slopes h),ae_restrict_mem posMeas] with g a b hg
    rw [l.average h,diagonal,b] at a
    exact mul_left_cancel₀ (ne_of_gt (show 0 < g from hg)) a.symm
  · intro e
    filter_upwards [e,ae_restrict_of_ae (l.slopes h)] with g a b
    rw [l.average h,diagonal,b,a]

/-- Equation 7 including the untreated atom. -/
theorem Linear.regression (l : M.Linear μ B) (h : M.Regular μ) (s : Design μ)
    (pt : M.parallel μ) :
    M.strong μ ↔ ∀ᵐ g ∂μ, M.own g =
      control (M.law μ) + treated μ (M.meanSlope B) * g := by
  rw [l.strongIff h s pt]
  constructor
  · intro a
    filter_upwards [(ae_restrict_iff' posMeas).mp a,l.slopes h,h.ordinary s pt,s.nonneg]
      with g b c e hg
    rcases hg.eq_or_lt with z|z
    · subst g; simp [h.baseline s]
    rw [diagonal,c,b z] at e
    linarith
  · intro a
    filter_upwards [ae_restrict_of_ae a,ae_restrict_of_ae (l.slopes h),
      ae_restrict_of_ae (h.ordinary s pt),ae_restrict_mem posMeas] with g b c e hg
    rw [diagonal,c,b] at e
    apply mul_left_cancel₀ (ne_of_gt (show 0 < g from hg))
    linarith

end Study

end
end CausalEconometrics.ContinuousDiD
