import ProfileInference.JointRatio

/-! ATE as a difference of two unnormalized ATT scores. Reversing the
treatment labels lets the validation theorem apply to both arms. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
open Population
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {H : Population X μ δ}
variable [DecidableEq K] {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}
open CrossFit
open Influence

/-- Extend the control regression model by the treated conditional mean
and the other side of overlap. -/
structure Treated (H : Population X μ δ) where
  m : X → ℝ
  mm : Measurable m
  mean : ∀ x, m x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ x, δ ≤ H.p x
  moment : ∀ g : X → ℝ, Measurable g → Integrable (g ∘ H.x) μ →
    ∫ z, H.a z*(H.y z - m (H.x z))*g (H.x z) ∂μ = 0

def Treated.reverse (J : Treated H) : Population X μ δ where
  x := H.x
  a := fun z => 1 - H.a z
  y := H.y
  p := fun x => 1 - H.p x
  m := J.m
  mx := H.mx
  ma := measurable_const.sub H.ma
  my := H.my
  mp := measurable_const.sub H.mp
  mm := J.mm
  pos := H.pos
  binary z := by rcases H.binary z with e|e <;> simp [e]
  unit := H.unit
  prob x := ⟨by linarith [(H.prob x).2],by linarith [(H.prob x).1]⟩
  mean := J.mean
  overlap x := by simpa only [sub_sub_cancel] using J.overlap x
  treatment g mg ig := by
    simp only [show ∀ a p : ℝ, 1-a-(1-p) = -(a-p) by intros; ring, neg_mul,
      integral_neg,H.treatment g mg ig,neg_zero]
  control g mg ig := by
    simp only [sub_sub_cancel]
    exact J.moment g mg ig

theorem augmentedDifference (a y q r f g : ℝ) (hq : 0 < 1-q) (hr : 0 < 1-r) :
    numerator a y q f - numerator (1-a) y r g =
      (g + a*(y-g)/(1-r)) - (f + (1-a)*(y-f)/(1-q)) := by
  unfold numerator
  field_simp
  ring

theorem unitIntegrable {v : Z → ℝ} (mv : Measurable v)
    (bound : ∀ z, v z ∈ Set.Icc (0:ℝ) 1) : Integrable v μ := by
  apply (integrable_const (1:ℝ)).mono' mv.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (bound z).1]
  exact (bound z).2

theorem Population.imputationMean (H : Population X μ δ) :
    ∫ z, H.oracle z ∂μ = (∫ z, H.y z ∂μ) - ∫ z, H.m (H.x z) ∂μ := by
  have iy := unitIntegrable (μ := μ) H.my H.unit
  have im := unitIntegrable (μ := μ) (H.mm.comp H.mx) (fun z => H.mean (H.x z))
  have tr : Integrable H.treatedResidual μ := by
    apply (iy.sub im).bdd_mul (c := 1) H.ma.aestronglyMeasurable
    filter_upwards with z
    rcases H.binary z with e|e <;> simp [e]
  have zero := H.control (fun _ => 1) measurable_const (integrable_const _)
  simp only [mul_one] at zero
  have eq (z) : (1-H.a z)*(H.y z-H.m (H.x z)) =
      (H.y z-H.m (H.x z))-H.treatedResidual z := by unfold treatedResidual; ring
  simp_rw [eq] at zero
  erw [integral_sub (iy.sub im) tr,integral_sub iy im,sub_eq_zero] at zero
  exact H.oracleMean.trans zero.symm

def Treated.ate (J : Treated H) := ∫ z, J.m (H.x z) - H.m (H.x z) ∂μ

theorem Treated.ateIdentity (J : Treated H) :
    (∫ z, H.oracle z ∂μ) - (∫ z, J.reverse.oracle z ∂μ) = J.ate := by
  rw [H.imputationMean,J.reverse.imputationMean]
  have im := unitIntegrable (μ := μ) (H.mm.comp H.mx) (fun z => H.mean (H.x z))
  have ij := unitIntegrable (μ := μ) (J.mm.comp H.mx) (fun z => J.mean (H.x z))
  unfold ate
  erw [integral_sub ij im]
  simp only [Treated.reverse,Function.comp_apply]
  ring

def armDifference (J : Treated H) (L₀ : ∀ k, Learner H split k)
    (L₁ : ∀ k, Learner J.reverse split k) (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :=
  fitted L₀ U n i t - fitted L₁ U n i t

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
/-- Both denominator probabilities correspond to the arm being evaluated.
In npcausal::ate the two probabilities sum to one. -/
theorem armFormula (J : Treated H) (L₀ : ∀ k, Learner H split k)
    (L₁ : ∀ k, Learner J.reverse split k) (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) (hi : i < n) :
    let k := split n i
    let train := block U (training k split n) t
    let z := U i t
    let x := H.x z
    let f := (L₀ k).f n train x
    let g := (L₁ k).f n train x
    armDifference J L₀ L₁ U n i t =
      (g + H.a z*(H.y z-g)/(1-(L₁ k).q n train x)) -
      (f + (1-H.a z)*(H.y z-f)/(1-(L₀ k).q n train x)) := by
  intro k train z x f g
  simp only [armDifference,fitted,hi,ite_true]
  exact augmentedDifference _ _ _ _ _ _
    (H.pos.trans_le (((L₀ k).good n train).overlap x))
    (H.pos.trans_le (((L₁ k).good n train).overlap x))

end
end CausalEconometrics.ATT
