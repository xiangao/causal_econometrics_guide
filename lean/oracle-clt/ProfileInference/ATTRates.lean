import ProfileInference.ATTNuisance

/-! The prediction errors are population mean squared errors at a fixed
training draw. The rates are in probability over training draws. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
open Population
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {H : Population X μ δ}

structure PredictionRates (P : Measure Ω) (e g : ℕ → Ω → ℝ) : Prop where
  propensity : TendstoInMeasure P e atTop 0
  control : TendstoInMeasure P g atTop 0
  product : TendstoInMeasure P (fun (n : ℕ) t =>
    Real.sqrt n * (Real.sqrt (e n t) * Real.sqrt (g n t))) atTop 0

theorem PredictionRates.validation {e g : ℕ → Ω → ℝ} (rate : PredictionRates P e g)
    (me : ∀ n, Measurable (e n)) (mg : ∀ n, Measurable (g n)) (δ : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) t => 2 * riskBound δ (e n t) (g n t) +
      n * biasBound δ (e n t) (g n t) ^ 2) atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    dsimp [riskBound,biasBound]; fun_prop)).2
  intro ns mono
  obtain ⟨a,ha,ea⟩ := (rate.propensity.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,eb⟩ := (rate.control.comp
    (mono.tendsto_atTop.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨c,hc,ec⟩ := (rate.product.comp
    (mono.tendsto_atTop.comp (ha.tendsto_atTop.comp hb.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨a ∘ b ∘ c,ha.comp (hb.comp hc),?_⟩
  filter_upwards [ea,eb,ec] with t he hg hp
  have he' := he.comp (hb.tendsto_atTop.comp hc.tendsto_atTop)
  have hg' := hg.comp hc.tendsto_atTop
  have lim := (((hg'.div_const (δ^2)).add (he'.div_const (4*δ^3))).const_mul 2).add
    ((hp.const_mul δ⁻¹).pow 2)
  simp only [Pi.zero_apply,zero_div,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at lim
  apply lim.congr
  intro j
  simp only [Function.comp_apply,riskBound,biasBound,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

omit [IsProbabilityMeasure P] in
theorem measurableMSE (H : Population X μ δ) {g : Ω → X → ℝ}
    (mg : Measurable (Function.uncurry g)) :
    Measurable (fun t => H.mse (g t)) := by
  have m : Measurable (Function.uncurry (fun t z => g t (H.x z)^2)) :=
    (mg.comp (measurable_fst.prodMk (H.mx.comp measurable_snd))).pow_const 2
  exact (m.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

variable [DecidableEq K]
/-- Training observations are indexed by the complement of the validation
fold within the first n records. Its size need not be constant across folds. -/
def training (k : K) (split : ℕ → ℕ → K) (n : ℕ) :=
  (Finset.range n).filter (fun i => split n i ≠ k)

def testing (k : K) (split : ℕ → ℕ → K) (n : ℕ) :=
  (Finset.range n).filter (fun i => split n i = k)

def block (U : ℕ → Ω → Z) (s : Finset ℕ) (t : Ω) (i : s) := U i.val t

theorem measurableBlock {U : ℕ → Ω → Z} (mU : ∀ i, Measurable (U i)) (s : Finset ℕ) :
    Measurable (block U s) := Measurable.of_eval fun i => mU i.val

/-- Independence of the two data blocks follows from independence of
subjects, even when the same records train another fold's learner. -/
theorem splitLaw {U : ℕ → Ω → Z} (mU : ∀ i, Measurable (U i)) (ind : iIndepFun U P)
    (k : K) (split : ℕ → ℕ → K) (n : ℕ) :
    let L := block U (training k split n)
    let W := block U (testing k split n)
    IdentDistrib (fun t => (L t,W t)) (Prod.map L W) P (P.prod P) := by
  intro L W
  have dis : Disjoint (training k split n) (testing k split n) := by
    simp [training,testing,Finset.disjoint_left]
    exact fun _ _ ne _ => ne
  have h : IndepFun L W P := ind.indepFun_finset _ _ dis mU
  have ml := measurableBlock mU (training k split n)
  have mw := measurableBlock mU (testing k split n)
  exact ⟨(ml.prodMk mw).aemeasurable,(ml.prodMap mw).aemeasurable,
    (h.map_prod_eq_prod_map_map ml.aemeasurable mw.aemeasurable).trans
      (Measure.map_prod_map P P ml mw)⟩

end
end CausalEconometrics.ATT
