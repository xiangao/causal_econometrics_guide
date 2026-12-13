import ProfileInference.CrossFit
import ProfileInference.ATTCoverage

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {A S : ℕ → Ω → ℝ} {θ t : ℝ} {F : ℕ → ℕ → Ω → ℝ}
open CrossFit

variable {K T V : Type*} [Fintype K] [DecidableEq K]
  [MeasurableSpace T] [MeasurableSpace V]
  {Q : Measure T} {R : Measure V} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

/-- A fold assignment may itself be random. Zero out all other rows. -/
def masked (fold : ℕ → ℕ → Ω → K) (S : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ)
    (k : K) (n i : ℕ) (ω : Ω) := if fold n i ω = k then F n i ω - S i ω else 0

variable {fold : ℕ → ℕ → Ω → K}

theorem foldSum (val : ∀ k, Validation P Q R (masked fold S F k))
    (g : ℕ → ℝ → ℝ) (zero : ∀ n, g n 0 = 0)
    (meas : ∀ n, Measurable (fun ω => ∑ i ∈ Finset.range n, g n (F n i ω - S i ω)))
    (transfer : ∀ (s : ℕ → ℕ) (d : ℕ → ℕ → ℝ),
      Tendsto (fun j => loss (s j) (d j)) atTop (𝓝 0) →
      Tendsto (fun j => ∑ i ∈ Finset.range (s j), g (s j) (d j i)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range n, g n (F n i ω - S i ω)) atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := ProfileInference.simultaneous P
    (fun k n ω => loss n (fun i => masked fold S F k n i ω))
    (fun k => (val k).limit) ns mono
  refine ⟨sub,inc,?_⟩
  filter_upwards [ae] with ω he
  have lim := tendsto_finsetSum Finset.univ (fun k _ =>
    transfer (ns ∘ sub) (fun j i => masked fold S F k (ns (sub j)) i ω) (he k))
  simp only [Finset.sum_const_zero] at lim
  apply lim.congr
  intro j
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [masked,apply_ite (g _),zero]

theorem foldRates (val : ∀ k, Validation P Q R (masked fold S F k))
    (ms : ∀ i, Measurable (S i)) (mf : ∀ n i, Measurable (F n i)) :
    smallMean P S F ∧ smallSquare P S F := by
  constructor
  · have lim := foldSum val (fun n x => Real.sqrt n * (x / n)) (by simp)
      (fun n => by fun_prop) (by
        intro s d he
        have upper := he.sqrt
        rw [Real.sqrt_zero] at upper
        have le (j) :
            |∑ i ∈ Finset.range (s j), Real.sqrt (s j) * (d j i / s j)| ≤
              Real.sqrt (loss (s j) (d j)) := by
          apply Real.le_sqrt_of_sq_le
          rw [sq_abs,← Finset.mul_sum,← Finset.sum_div,mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _),div_pow]
          by_cases hn : s j = 0
          · simp [hn,loss]
          have hp : (0:ℝ) < s j := by positivity
          unfold loss
          field_simp
          exact le_add_of_nonneg_right (by positivity)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using upper.neg) upper
          (fun j => (abs_le.mp (le j)).1) (fun j => (abs_le.mp (le j)).2))
    simpa only [← Finset.mul_sum,← Finset.sum_div,scoreMean,smallMean] using lim
  · have lim := foldSum val (fun n x => x^2 / n) (by simp)
      (fun n => by fun_prop) (by
        intro s d he
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        · intro j; positivity
        · intro j
          simp only [← Finset.sum_div,loss]
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _))
            (Nat.cast_nonneg _))
    simpa only [← Finset.sum_div,scoreMean,smallSquare] using lim

/-- Chapter 8. No independence between different validation folds is used. -/
theorem Study.crossFittedATT (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (val : ∀ k, Validation P Q R (masked fold S F k))
    (σ : NNReal) (pos : 0 < (σ : ℝ))
    (variance : Var[centered A S θ 0; P] / t^2 = (σ : ℝ)^2)
    (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (estimate A F) (fun n ω => scoreSE n (fun i => influence A F n i ω))
      θ σ z := by
  obtain ⟨rate,mse⟩ := foldRates val h.ms mf
  exact h.inference mf rate mse σ pos variance z hz

end
end CausalEconometrics.ATT
