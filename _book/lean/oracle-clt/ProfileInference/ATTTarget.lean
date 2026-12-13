import ProfileInference.ATTTraining

/-! The observed-law target is the mean treated residual relative to
the true control regression. Causal interpretation requires identification. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
open Population
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {H : Population X μ δ}

namespace Population

variable (H : Population X μ δ)

def fraction := ∫ z, H.a z ∂μ

def treatedResidual (z : Z) := H.a z * (H.y z - H.m (H.x z))

def target := (∫ z, H.treatedResidual z ∂μ) / H.fraction

def oracle (z : Z) := numerator (H.a z) (H.y z) (H.p (H.x z)) (H.m (H.x z))

def score (z : Z) := H.oracle z - H.a z * H.target

attribute [local fun_prop] Population.mx Population.ma Population.my Population.mp Population.mm

omit [IsProbabilityMeasure μ] in
theorem measurableOracle : Measurable H.oracle := by unfold oracle numerator; fun_prop

omit [IsProbabilityMeasure μ] in
theorem measurableScore : Measurable H.score := by
  exact H.measurableOracle.sub (H.ma.mul measurable_const)

omit [IsProbabilityMeasure μ] in
theorem unitTreatment (z : Z) : H.a z ∈ Set.Icc (0:ℝ) 1 := by
  rcases H.binary z with e|e <;> simp [e]

theorem treatmentMoment : MemLp H.a 2 μ := by
  apply MemLp.of_bound H.ma.aestronglyMeasurable 1
  filter_upwards with z
  rcases H.binary z with e|e <;> simp [e]

theorem oracleMoment : MemLp H.oracle 2 μ := by
  apply MemLp.of_bound H.measurableOracle.aestronglyMeasurable δ⁻¹
  filter_upwards with z
  have pos := H.pos
  have hp := pos.trans_le (H.overlap (H.x z))
  rw [Real.norm_eq_abs,oracle,numerator,
    show H.a z - (1-H.a z)*H.p (H.x z)/(1-H.p (H.x z)) =
      (H.a z-H.p (H.x z))/(1-H.p (H.x z)) by field_simp; ring,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _)
    (probabilityGap (H.unit z) (H.mean (H.x z)))).trans
  exact (weightBound pos (H.overlap _)).trans
    (mul_le_of_le_one_right (by positivity) (probabilityGap (H.unitTreatment z) (H.prob _)))

theorem scoreMoment : MemLp H.score 2 μ :=
  H.oracleMoment.sub (H.treatmentMoment.mul_const H.target)

theorem oracleMean : ∫ z, H.oracle z ∂μ = ∫ z, H.treatedResidual z ∂μ := by
  let g := fun x => H.p x/(1-H.p x)
  have mg : Measurable g := by unfold g; fun_prop
  have pos := H.pos
  have ig : Integrable (g ∘ H.x) μ := by
    apply (integrable_const δ⁻¹).mono' (mg.comp H.mx).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    apply (weightBound pos (H.overlap (H.x z))).trans
    rw [abs_of_nonneg (H.prob _).1]
    exact mul_le_of_le_one_right (by positivity) (H.prob _).2
  have tr : Integrable H.treatedResidual μ := by
    apply (integrable_const (1:ℝ)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold treatedResidual; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,treatedResidual,abs_mul]
    rcases H.binary z with e|e
    · simp [e]
    · simpa [e] using probabilityGap (H.unit z) (H.mean (H.x z))
  let c := fun z => (1-H.a z)*(H.y z - H.m (H.x z))*g (H.x z)
  have eq : H.treatedResidual - H.oracle = c := by
    funext z
    dsimp [treatedResidual,oracle,c,g,numerator]
    ring
  have h : ∫ z, (H.treatedResidual - H.oracle) z ∂μ = 0 := by
    rw [eq]
    exact H.control g mg ig
  rw [integral_sub' tr (H.oracleMoment.integrable (by norm_num)),sub_eq_zero] at h
  exact h.symm

theorem centeredMean (pos : 0 < H.fraction) : ∫ z, H.score z ∂μ = 0 := by
  unfold score
  rw [integral_sub (H.oracleMoment.integrable (by norm_num))
    ((H.treatmentMoment.integrable (by norm_num)).mul_const _),
    H.oracleMean,integral_mul_const,sub_eq_zero]
  exact (mul_div_cancel₀ _ pos.ne').symm

omit [IsProbabilityMeasure P] in
theorem study {U : ℕ → Ω → Z} (s : Sample P μ U) (pos : 0 < H.fraction) :
    Study P (fun i => H.a ∘ U i) (fun i => H.oracle ∘ U i) H.target H.fraction := by
  have law (i) := (s.law i).identDistrib HasLaw.id
  have ident (i) := (s.law i).identDistrib (s.law 0)
  exact {
    ma := fun i => H.ma.comp (s.meas i)
    ms := fun i => H.measurableOracle.comp (s.meas i)
    binary := fun i t => H.binary _
    treatment := fun _ _ ne => (s.ind.indepFun ne).comp H.ma H.ma
    same := fun i => (ident i).comp H.ma
    fraction := ((law 0).comp H.ma).integral_eq
    pos := pos
    moment := ((law 0).comp H.measurableScore).memLp_iff.mpr H.scoreMoment
    indep := s.ind.comp (fun _ => H.score) (fun _ => H.measurableScore)
    ident := fun i => (ident i).comp H.measurableScore
    center := (((law 0).comp H.measurableScore).integral_eq).trans (H.centeredMean pos) }

end Population
end
end CausalEconometrics.ATT
