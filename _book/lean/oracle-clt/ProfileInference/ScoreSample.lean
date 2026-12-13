import ProfileInference.ScoreBound

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Vec I} {b : ℕ → Ω → Vec J}

def avg (X : ℕ → Ω → Vec I) (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ∑ i ∈ range n, X i ω

/-- X i contains all the requisite products for unit i. Square integrability
of a product can be obtained from fourth moments of its two factors. -/
structure Sample (P : Measure Ω) (X : ℕ → Ω → Vec I) (μ : Vec I) : Prop where
  meas : ∀ i, Measurable (X i)
  ind : iIndepFun X P
  law : ∀ i, IdentDistrib (X i) (X 0) P P
  moment : MemLp (X 0) 2 P
  mean : (∫ ω, X 0 ω ∂P) = μ

omit [IsProbabilityMeasure P] in
theorem Sample.measAvg (s : Sample P X μ) (n : ℕ) : Measurable (avg X n) :=
  (Finset.measurable_fun_sum (range n) fun i _ => s.meas i).const_smul (n:ℝ)⁻¹

theorem Sample.limit (s : Sample P X μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => avg X n ω) atTop (𝓝 μ) := by
  rw [← s.mean]
  exact strong_law_ae X (s.moment.integrable (by norm_num))
    (fun _ _ ne => s.ind.indepFun ne) s.law

theorem Sample.center (s : Sample P X μ) {A : Vec I →L[ℝ] ℝ} (ha : A μ = 0) :
    (∫ ω, A (X 0 ω) ∂P) = 0 := by
  rw [A.integral_comp_comm (s.moment.integrable (by norm_num)),s.mean,ha]

theorem Sample.normal (s : Sample P X μ) {A : Vec I →L[ℝ] ℝ} (ha : A μ = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * A (avg X n ω)) atTop id
      (fun _ => P) (gaussianReal 0 (Var[fun ω => A (X 0 ω); P]).toNNReal) := by
  have h := Influence.oracleATELimit P X s.ind s.law A A.continuous.measurable 0
    (s.center ha) (s.moment.continuousLinearMap_comp A)
  apply h.congr _ EventuallyEq.rfl
  intro n
  filter_upwards with ω
  simp only [avg,map_smul,smul_eq_mul,map_sum,mul_zero,sub_zero,← mul_assoc]
  by_cases hn : n = 0
  · simp [hn]
  have pos : 0 < Real.sqrt n := by positivity
  have sq := Real.sq_sqrt (Nat.cast_nonneg n)
  congr 1
  field_simp
  nlinarith

theorem Regular.centerIF (h : Regular F c θ μ) :
    influence F c θ μ μ = 0 := by simp [influence,h.center]

def variance (P : Measure Ω) (X : ℕ → Ω → Vec I)
    (F : Score I J) (c : Vec J → ℝ) (θ : Vec J) (μ : Vec I) :=
  Var[fun ω => influence F c θ μ (X 0 ω); P]

/-- Numerical score accuracy is imposed on the average score. -/
structure Fit (P : Measure Ω) (X : ℕ → Ω → Vec I) (F : Score I J) (θ : Vec J)
    (b : ℕ → Ω → Vec J) : Prop where
  meas : ∀ n, Measurable (b n)
  consistent : ∀ᵐ ω ∂P, Tendsto (fun n => b n ω) atTop (𝓝 θ)
  accuracy : TendstoInMeasure P (fun (n : ℕ) ω =>
    Real.sqrt n * ‖F (b n ω) (avg X n ω)‖) atTop 0

end
end CausalEconometrics.QMLInference
