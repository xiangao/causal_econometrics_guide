import ProfileInference.LocalEfficiency

/-! Chapter 8, doubleml-irm. The R option "truncate" caps both
inverse weights. All observations stay in the estimating equation. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

def truncate (δ q : ℝ) := max δ (min q (1-δ))

theorem interval (q : ℝ) (h : δ ≤ 1-δ) :
    truncate δ q ∈ Set.Icc δ (1-δ) :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem unchanged {p : ℝ} (hp : p ∈ Set.Icc δ (1-δ)) :
    truncate δ p = p := by rw [truncate,min_eq_left hp.2,max_eq_right hp.1]

theorem clipGain (q : ℝ) {p : ℝ} (hp : p ∈ Set.Icc δ (1-δ)) :
    (p-truncate δ q)^2 + (q-truncate δ q)^2 ≤ (p-q)^2 := by
  unfold truncate
  rcases le_total q δ with lo|lo
  · rw [min_eq_left (lo.trans (hp.1.trans hp.2)),max_eq_left lo]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr lo)]
  rcases le_total q (1-δ) with hi|hi
  · rw [min_eq_left hi,max_eq_right lo]; simp
  rw [min_eq_right hi,max_eq_right (hp.1.trans hp.2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hi)]

theorem clipComplement (q : ℝ) (h : δ ≤ 1-δ) :
    truncate δ (1-q) = 1-truncate δ q := by
  unfold truncate
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem clipUnit (q : ℝ) (p : 0 < δ) (h : δ ≤ 1-δ) :
    truncate δ q ∈ Set.Icc (0:ℝ) 1 :=
  ⟨p.le.trans (interval q h).1,(interval q h).2.trans (by linarith)⟩

theorem clipMeas {q : X → ℝ} (mq : Measurable q) :
    Measurable (fun x => truncate δ (q x)) := by unfold truncate; fun_prop

theorem mseClip (H : Population X μ δ) (both : ∀ x, δ ≤ H.p x)
    {q : X → ℝ} (mq : Measurable q) (uq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) :
    H.mse (H.p - fun x => truncate δ (q x)) ≤ H.mse (H.p-q) := by
  have hp (x) : H.p x ∈ Set.Icc δ (1-δ) :=
    ⟨both x,by linarith [H.overlap x]⟩
  have tc := Efficiency.testUnit (clipMeas (δ := δ) mq)
    (fun x => clipUnit _ H.pos ((hp x).1.trans (hp x).2))
  have tq := Efficiency.testUnit mq uq
  apply integral_mono (((Efficiency.pTest H).sub tc).comp H.mx).square
    (((Efficiency.pTest H).sub tq).comp H.mx).square
  intro z
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (clipGain (q (H.x z)) (hp (H.x z)))

omit [IsProbabilityMeasure P] in
theorem smaller {e r : ℕ → Ω → ℝ}
    (h : TendstoInMeasure P e atTop 0) (nn : ∀ n t, 0 ≤ r n t)
    (le : ∀ n t, r n t ≤ e n t) : TendstoInMeasure P r atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε p)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro t
  simp only [Set.mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero]
  rw [abs_of_nonneg (nn n t)]
  exact fun b => (b.trans (le n t)).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
theorem ratesClip {e r g : ℕ → Ω → ℝ}
    (rates : PredictionRates P e g) (nn : ∀ n t, 0 ≤ r n t)
    (le : ∀ n t, r n t ≤ e n t) : PredictionRates P r g := by
  refine ⟨smaller rates.propensity nn le,rates.control,
    smaller rates.product (fun n t => by positivity) ?_⟩
  intro n t
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le n t)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end
end CausalEconometrics.IRM
