import ProfileInference.MediationFitted

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
  {Ξ I J K : Type} [MeasurableSpace Ξ] [Fintype I] [Fintype J] [Fintype K]
  {μ : Measure Ξ} {U : ℕ → Ξ → Ω}
open Cox Metric ATT
namespace Logistic

variable [DecidableEq I] {C : Set Ω} {M N : Ω → I} {R : I → Ω → ℝ}

def mix (q : I → Fit P μ U G J) (s : I → Fit P μ U G K) (n : ℕ) (ω : Ξ) :=
  ∑ i, empirical (fun p : (J → ℝ) × (K → ℝ) =>
    predict (q i).eval p.1 * predict (s i).eval p.2) U n ω
      ((q i).estimate n ω,(s i).estimate n ω)

omit [IsProbabilityMeasure P] in
theorem both (q : Fit P μ U G J) (s : Fit P μ U G K) :
    Predict G (fun p : (J → ℝ) × (K → ℝ) => predict q.eval p.1 * predict s.eval p.2) := by
  have a := prediction q.base
  have b := prediction s.base
  exact ⟨fun _ => (a.meas _).mul (b.meas _),
    fun z => ((a.cont z).comp continuous_fst).mul ((b.cont z).comp continuous_snd),
    fun _ _ => mul_nonneg (a.lower _ _) (b.lower _ _),
    fun _ _ => (mul_le_of_le_one_right (a.lower _ _) (b.upper _ _)).trans (a.upper _ _)⟩

/-- Fit the two collections on the same sample. The prediction columns
encode the intervention levels, including any interactions. -/
theorem natural (data : Sample μ P U) (source : Source P G C M N)
    (cells : ∀ i, Cell P G A (cat M i) Y (R i))
    (cross : ∀ i, exchange P G (cat N i) (R i))
    (q : I → Fit P μ U G J) (s : I → Fit P μ U G K)
    (qok : ∀ i, predict (q i).eval (q i).limit =ᵐ[P] outcome P G A (cat M i) Y)
    (sok : ∀ i, predict (s i).eval (s i).limit =ᵐ[P] propensity (P.restrict C) G (cat M i)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mix q s n ω) atTop (𝓝 (∫ x, R (N x) x ∂P)) := by
  let g (i : I) (p : (J → ℝ) × (K → ℝ)) :=
    predict (q i).eval p.1 * predict (s i).eval p.2
  let t (i : I) := ((q i).limit,(s i).limit)
  have h (i : I) : Local P (g i) (t i) (fun _ => 1) :=
    (both (q i) (s i)).regular source.sub _
  have l (i : I) : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      empirical (g i) U n ω ((q i).estimate n ω,(s i).estimate n ω)) atTop
      (𝓝 (∫ x, g i (t i) x ∂P)) := by
    filter_upwards [(h i).moving data,(q i).target.consistent data (q i).accurate,
      (s i).target.consistent data (s i).accurate] with ω a b c
    exact a _ (b.prodMk_nhds c)
  have e : (∑ i, ∫ x, g i (t i) x ∂P) = ∫ x, R (N x) x ∂P := by
    rw [← integral_finsetSum _ (fun i _ => (h i).integrable),← source.formula cells cross]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr qok,ae_all_iff.mpr sok] with x a b
    rw [standard,Finset.sum_apply]
    exact sum_congr rfl fun i _ => (congrArg₂ (· * ·) (a i) (b i)).trans (mul_comm _ _)
  rw [← e]
  filter_upwards [ae_all_iff.mpr l] with ω a
  exact tendsto_finsetSum univ fun i _ => a i

end Logistic

end
end CausalEconometrics.Mediation
