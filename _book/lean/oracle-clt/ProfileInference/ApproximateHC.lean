import ProfileInference.HCZero

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {F : (I → ℝ) → ℝ}
    {A V : ℕ → (I → ℝ) → ℝ} {w : ℝ}

def numericalSE (U : ℕ → Ω → ℝ) (p : I → ℝ) (V : ℕ → (I → ℝ) → ℝ)
    (n : ℕ) (ω : Ω) := hcZero U p (V n) n ω

/-- HC0 coverage with a numerical estimate and any consistent working
variance. Only the initial study needs to satisfy these two rates. -/
theorem UniformSeeds.approximateHC (sample : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p)
    (close : TendstoInMeasure P (fun n ω => root n *
      (A n (table U p n ω) - F (table U p n ω))) atTop 0)
    (consistent : TendstoInMeasure P (fun n ω => V n (table U p n ω)) atTop (fun _ => w))
    (wp : 0 < w) (pos : 0 < deltaVariance F p) {z : ℝ} (hz : 0 ≤ z) :
    let T := fun n => fitted U p (A n) n
    let se := numericalSE U p V
    let c := z * (Real.sqrt w / Real.sqrt (deltaVariance F p))
    Tendsto (fun n => P {ω | F p ∈ Set.Icc (T n ω - z * se n ω)
      (T n ω + z * se n ω)}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-c) c))) := by
  intro T se c
  let σ : NNReal := ⟨Real.sqrt (deltaVariance F p),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ : ℝ) := Real.sqrt_pos.mpr pos
  have sq : (σ : ℝ)^2 = deltaVariance F p := Real.sq_sqrt pos.le
  let k := Real.sqrt w / (σ:ℝ)
  have kp : 0 < k := div_pos (Real.sqrt_pos.mpr wp) sp
  have normal : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - F p))
      atTop id (fun _ => P) (gaussianReal 0 (deltaVariance F p).toNNReal) := by
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (sample.samplingLimit hp df)
    · convert close using 1
      funext n ω
      simp only [T,fitted,root,Pi.sub_apply]
      ring
    exact fun n => (measurable_const.mul ((tableStatistic (sample.tableMeas p n)
      (tableRational _ _ _) (A n)).sub measurable_const)).aemeasurable
  rw [← sq,Real.toNNReal_pow sp.le,Real.toNNReal_coe] at normal
  let S := fun n ω => se n ω / k
  have ms (n) : Measurable (S n) :=
    (((tableStatistic (sample.tableMeas p n) (tableRational U p n) (V n)).sqrt).div_const _).div_const _
  have scale : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * S n ω) atTop
      (fun _ => (σ : ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (measurable_const.mul (ms n)).aestronglyMeasurable)).mpr
    intro ns inc
    obtain ⟨l,hl,sub⟩ := (consistent.comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨l,hl,?_⟩
    filter_upwards [sub] with ω path
    have lim := path.sqrt.div_const k
    have eq : Real.sqrt w / k = (σ:ℝ) := by unfold k; field_simp
    change Tendsto _ _ (𝓝 (Real.sqrt w / k)) at lim
    rw [eq] at lim
    apply lim.congr'
    filter_upwards [(inc.comp hl).tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < ns (l i) at hi
    simp only [S,se,numericalSE,hcZero,Function.comp_apply,Pi.mul_apply]
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : Real.sqrt (ns (l i)) ≠ 0)]
  have cov := (waldFromScale σ sp ms (by simp [S,se,numericalSE,hcZero]) scale normal
    c (mul_nonneg hz kp.le)).2.2
  have same (n ω) : c * S n ω = z * se n ω := by
    change z*k * (se n ω / k) = _
    field_simp
  simp_rw [same] at cov
  exact cov

end
end CausalEconometrics.Bootstrap
