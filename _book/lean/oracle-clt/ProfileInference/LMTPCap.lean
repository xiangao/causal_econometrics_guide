import ProfileInference.LMTPBook

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

/-- lmtp 1.5.4 bounds the classifier output and floors the denominator
of the odds at .001. Quantile trimming can only lower the result. -/
def ratio (p cap : ℝ) := min (p/(1-min p 0.999)) cap

theorem ratioBound {p cap : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ cap) :
    ratio p cap ∈ Set.Icc (0:ℝ) 1000 := by
  have h : 0.001 ≤ 1 - min p 0.999 := by linarith [min_le_right p (0.999:ℝ)]
  have pos : 0 < 1 - min p 0.999 := by linarith
  exact ⟨le_min (div_nonneg hp.1 pos.le) hc,
    (min_le_left _ _).trans ((div_le_iff₀ pos).mpr (by linarith [hp.2]))⟩

def Bounded (w : Weight) := w.first ∈ Set.Icc (0:ℝ) 1000 ∧ w.path ≤ 1000000

theorem cumulativeBound {p q c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c) :
    Bounded (cumulative (ratio p c) (ratio q c)) := by
  have a := ratioBound hp hc
  have b := ratioBound hq hc
  exact ⟨a,(mul_le_mul a.2 b.2 b.1 (by norm_num)).trans (by norm_num)⟩

def extreme : Set Record :=
  (((Set.Ioc 0 1 ×ˢ Set.Ioo (-1001) (-1000)) ×ˢ {(true,true)}) ×ˢ Set.Ioo 1 2)

theorem extremeMeas : MeasurableSet extreme :=
  ((measurableSet_Ioc.prod measurableSet_Ioo).prod (measurableSet_singleton _)).prod
    measurableSet_Ioo

theorem extremePos : population extreme ≠ 0 := by
  have g : normal (Set.Ioo (-1001) (-1000)) ≠ 0 := by
    intro he
    have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero he
    norm_num [Real.volume_Ioo] at h
  have f : normal (Set.Ioo 1 2) ≠ 0 := by
    intro he
    have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero he
    norm_num [Real.volume_Ioo] at h
  have ac : reference ≪ histories := by
    apply withDensity_absolutelyContinuous'
    · have := chanceMeas; fun_prop
    filter_upwards with h
    apply ENNReal.coe_ne_zero.mpr
    exact ne_of_gt (show 0 < chance h from massPos h)
  rw [extreme,Measure.prod_prod]
  apply mul_ne_zero _ f
  intro he
  have h := ac he
  rw [Measure.prod_prod,Measure.count_singleton,mul_one,Measure.prod_prod] at h
  have hb : baseline (Set.Ioc 0 1) = 1 := by
    simp [baseline,Measure.restrict_apply measurableSet_Ioc,Real.volume_Ioc]
  exact mul_ne_zero (by rw [hb]; exact one_ne_zero) g h

theorem largeWeight (x : Covariates) (hl : x.1 ≤ 1) (hz : x.2 < -1000) :
    10000000 ≤ (follow true x)⁻¹ := by
  rw [inverse,← Real.exp_add]
  have a : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) a 24
  rw [← Real.exp_nat_mul] at b
  have c : (24:ℕ) * (1:ℝ) ≤ intercept true + slope true * second x := by
    norm_num [intercept,slope,second]
    linarith
  linarith [b.trans (Real.exp_le_exp_of_le c)]

/-- On this positive-probability set the weight error times the
oracle innovations cannot be small, even with outcome-dependent fits. -/
theorem noiseFloor {z : Record} (hz : z ∈ extreme) (f : Fit) (h : Bounded f.w) :
    1 ≤ (f.noise (policy true z))^2 := by
  rcases z with ⟨⟨x,p⟩,e⟩
  obtain ⟨⟨⟨hl,hz⟩,hp⟩,he⟩ := hz
  change p = (true,true) at hp
  subst p
  have large := largeWeight x hl.2 hz.2
  have eq : f.noise (policy true ((x,true,true),e)) =
      (f.w.first-2)*(0.5*x.2) + (f.w.path-2*(follow true x)⁻¹)*(0.3*e) := by
    simp [Fit.noise,Fit.dw,Fit.dp,policy,regression,cumulative,outcome,q₁,q₂,prob,follow,second]
    ring_nf; simp
  rw [eq]
  have first : (f.w.first-2)*(0.5*x.2) ≤ 1001 := by
    nlinarith [h.1.1,hz.1,hz.2,mul_nonpos_of_nonneg_of_nonpos h.1.1 (show x.2 ≤ 0 by linarith [hz.2])]
  have last : (f.w.path-2*(follow true x)⁻¹)*(0.3*e) ≤ -2000 := by
    have w : f.w.path-2*(follow true x)⁻¹ ≤ -19000000 := by linarith [h.2]
    have b := mul_le_mul_of_nonneg_right w (show 0 ≤ 0.3*e by linarith [he.1])
    linarith [he.1]
  nlinarith [sq_nonneg ((f.w.first-2)*(0.5*x.2) + (f.w.path-2*(follow true x)⁻¹)*(0.3*e)+1)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Record} {f : ℕ → ℕ → Ω → Fit}

/-- This obstruction concerns approximation by the untrimmed oracle.
It is not a claim about the size of the coverage error at n = 1500. -/
theorem cappedNoise (s : Sample P population U)
    (bound : ∀ᵐ t ∂P, ∀ n i, i < n → Bounded (f n i t).w) :
    ¬ MSE P ((arm true f).delta U Fit.noise) := by
  intro h
  let g : Record → ℝ := extreme.indicator 1
  have mg : Measurable g := measurable_const.indicator extremeMeas
  have ig : Integrable g population := (integrable_const _).indicator extremeMeas
  have hp : 0 < ∫ z, g z ∂population := by
    rw [show g = extreme.indicator (1 : Record → ℝ) from rfl,integral_indicator_one extremeMeas]
    exact ENNReal.toReal_pos extremePos (measure_ne_top _ _)
  obtain ⟨k,hk,hz⟩ := TendstoInMeasure.exists_seq_tendsto_ae h
  obtain ⟨t,⟨hl,h₀⟩,hb⟩ := (((BLP.Model.strong s mg ig).and hz).and bound).exists
  apply hp.not_ge
  apply le_of_tendsto_of_tendsto (hl.comp hk.tendsto_atTop) h₀
  filter_upwards with j
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : U i t ∈ extreme
  · rw [show g (U i t) = 1 from Set.indicator_of_mem e _]
    exact noiseFloor e _ (hb _ i (Finset.mem_range.mp hi))
  rw [show g (U i t) = 0 from Set.indicator_of_notMem e _]
  exact sq_nonneg _

theorem cappedAccuracy (s : Sample P population U)
    (bound : ∀ᵐ t ∂P, ∀ n i, i < n → Bounded (f n i t).w) :
    ¬ (arm true f).Accurate P U :=
  fun h => cappedNoise s bound h.noise.second

end
end CausalEconometrics.LMTP
