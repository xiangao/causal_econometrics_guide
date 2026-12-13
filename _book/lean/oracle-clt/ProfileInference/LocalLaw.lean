import ProfileInference.PathEfficiency

/-! Chapter 8. Local changes of the law of the first n observations.
The likelihood is the product of the n one-subject densities. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}

def step (h : ℝ) (n : ℕ) := h / Real.sqrt n

theorem stepZero (h : ℝ) : Tendsto (step h) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold step
  simpa only [step,div_eq_mul_inv,mul_zero] using a.const_mul h

def likelihood (U : ℕ → Ω → Z) (s : Z → ℝ) (h : ℝ) (n : ℕ) (ω : Ω) :=
  ∏ i : Fin n, tilt s (step h n) (U i ω)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem iidProduct {𝕜 : Type*} [RCLike 𝕜] (a : Sample P μ U)
    (n : ℕ) {g : Fin n → Z → 𝕜} (mg : ∀ i, Measurable (g i)) :
    (∫ ω, ∏ i : Fin n, g i (U i ω) ∂P) = ∏ i, ∫ z, g i z ∂μ := by
  have ind := a.ind.precomp (Fin.val_injective (n := n))
  rw [ind.integral_fun_prod_comp (f := g) (fun i => (a.meas _).aemeasurable)
    (fun i => (mg i).aestronglyMeasurable)]
  exact Finset.prod_congr rfl (fun i _ => (a.law _).integral_comp (mg i).aestronglyMeasurable)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem likelihoodTest (a : Sample P μ U) (hs : Test s) (h : ℝ) (n : ℕ) :
    Test (likelihood U s h n) := by
  have ht := hs.tilted (step h n)
  obtain ⟨M,p,b⟩ := ht.bound
  refine ⟨Finset.measurable_fun_prod _ (fun i _ => ht.meas.comp (a.meas _)),
    M^n,pow_pos p _,fun ω => ?_⟩
  unfold likelihood
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg (tilt s (step h n) (U (i : Fin n) ω)))
    (fun i _ => b (U i ω))

theorem Score.normalized (hs : Score μ s) (t : ℝ) : ∫ z, tilt s t z ∂μ = 1 := by
  simpa [hs.center] using tiltMoment (μ := μ) hs.toTest (testConst 1) t

omit [IsProbabilityMeasure P] in
theorem likelihoodMean (a : Sample P μ U) (hs : Score μ s) (h : ℝ) (n : ℕ) :
    ∫ ω, likelihood U s h n ω ∂P = 1 := by
  unfold likelihood
  rw [iidProduct a n (g := fun _ => tilt s (step h n)) (fun _ => (hs.tilted _).meas)]
  simp [hs.normalized]

open Classical in
/-- If the prescribed tilt fails to give a probability law for small n,
use the original law at those indices only. -/
def localLaw (P : Measure Ω) (U : ℕ → Ω → Z) (s : Z → ℝ) (h : ℝ) (n : ℕ) : Measure Ω :=
  let ν := P.withDensity fun ω => ENNReal.ofReal (likelihood U s h n ω)
  if IsProbabilityMeasure ν then ν else P

instance localProbability (U : ℕ → Ω → Z) (s : Z → ℝ) (h : ℝ) (n : ℕ) :
    IsProbabilityMeasure (localLaw P U s h n) := by
  unfold localLaw
  dsimp only
  split <;> assumption

theorem lawIntegral (a : Sample P μ U) (hs : Score μ s) {h : ℝ} {n : ℕ}
    (pos : ∀ z, 0 < tilt s (step h n) z) (g : Ω → ℝ) :
    (∫ ω, g ω ∂localLaw P U s h n) = ∫ ω, likelihood U s h n ω * g ω ∂P := by
  have nn (ω) : 0 ≤ likelihood U s h n ω :=
    (Finset.prod_pos (s := Finset.univ) (fun (i : Fin n) _ => pos (U i ω))).le
  have pr : IsProbabilityMeasure
      (P.withDensity fun ω => ENNReal.ofReal (likelihood U s h n ω)) := by
    constructor
    rw [densityMass (likelihoodTest a hs.toTest h n) nn, likelihoodMean a hs]
    simp
  unfold localLaw
  dsimp only
  rw [ite_eq_left pr]
  exact densityIntegral (likelihoodTest a hs.toTest h n) nn g

theorem eventuallyLocal (a : Sample P μ U) (hs : Score μ s) (h : ℝ) :
    ∀ᶠ n in atTop, ∀ g : Ω → ℝ,
      (∫ ω, g ω ∂localLaw P U s h n) = ∫ ω, likelihood U s h n ω * g ω ∂P := by
  filter_upwards [(stepZero h).eventually hs.positive] with n hn
  exact lawIntegral a hs hn

/-- In particular this factors all rectangle probabilities by taking
the gᵢ to be indicators. -/
theorem localProduct (a : Sample P μ U) (hs : Score μ s) (h : ℝ) :
    ∀ᶠ n in atTop, ∀ g : Fin n → Z → ℝ, (∀ i, Measurable (g i)) →
      (∫ ω, ∏ i : Fin n, g i (U i ω) ∂localLaw P U s h n) =
        ∏ i, ∫ z, g i z ∂μ.withDensity (fun z => ENNReal.ofReal (tilt s (step h n) z)) := by
  filter_upwards [(stepZero h).eventually hs.positive] with n hn
  intro g mg
  have test := hs.tilted (step h n)
  rw [lawIntegral a hs hn]
  simp_rw [likelihood, ← Finset.prod_mul_distrib, densityIntegral test (fun z => (hn z).le)]
  exact iidProduct a n (g := fun i z => tilt s (step h n) z * g i z)
    (fun i => test.meas.mul (mg i))

theorem localZero (a : Sample P μ U) (hs : Score μ s) (n : ℕ) (g : Ω → ℝ) :
    (∫ ω, g ω ∂localLaw P U s 0 n) = ∫ ω, g ω ∂P := by
  rw [lawIntegral a hs (by simp [tilt,step])]
  simp [likelihood,tilt,step]

end
end CausalEconometrics.Efficiency
