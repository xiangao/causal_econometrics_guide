import ProfileInference.ATTInterval

/-! Paired estimates. Use the same subject sequence in the two linear
expansions. The fitted rows can be dependent within and across estimators. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}

def avg (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) := scoreMean n (fun i => F n i t)

def linearError (U : ℕ → Ω → Z) (X : Z → ℝ) (T : ℕ → Ω → ℝ) (θ : ℝ)
    (n : ℕ) (t : Ω) := Real.sqrt n * (T n t - θ - scoreMean n (fun i => X (U i t)))

/-- A centered influence function, a first-order expansion and the empirical
mean square approximation for the actual rows used by the variance estimate. -/
structure Expansion (P : Measure Ω) (μ : Measure Z) (U : ℕ → Ω → Z)
    (X : Z → ℝ) (T : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) (θ : ℝ) : Prop where
  mx : Measurable X
  mt : ∀ n, Measurable (T n)
  mf : ∀ n i, Measurable (F n i)
  moment : MemLp X 2 μ
  center : ∫ z, X z ∂μ = 0
  linear : TendstoInMeasure P (linearError U X T θ) atTop 0
  rows : smallSquare P (fun i => X ∘ U i) F

theorem pairLimit {x y w : ℕ → Ω → ℝ}
    (hx : TendstoInMeasure P x atTop 0) (hy : TendstoInMeasure P y atTop 0)
    (mw : ∀ n, Measurable (w n))
    (transfer : ∀ᵐ t ∂P, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun j => x (k j) t) atTop (𝓝 0) → Tendsto (fun j => y (k j) t) atTop (𝓝 0) →
      Tendsto (fun j => w (k j) t) atTop (𝓝 0)) :
    TendstoInMeasure P w atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mw n).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨a,ha,ex⟩ := (hx.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,ey⟩ := (hy.comp (mono.tendsto_atTop.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨a ∘ b,ha.comp hb,?_⟩
  filter_upwards [ex,ey,transfer] with t h₁ h₂ h
  exact h (ns ∘ a ∘ b) (mono.tendsto_atTop.comp (ha.tendsto_atTop.comp hb.tendsto_atTop))
    (h₁.comp hb.tendsto_atTop) h₂

theorem meanCombo (n : ℕ) (a b : ℝ) (x y : ℕ → ℝ) :
    scoreMean n (fun i => a*x i + b*y i) = a * scoreMean n x + b * scoreMean n y := by
  simp only [scoreMean,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem squareCombo (n : ℕ) (a b : ℝ) (x y : ℕ → ℝ) :
    scoreMean n (fun i => (a*x i + b*y i)^2) ≤
      2*a^2 * scoreMean n (fun i => x i ^ 2) + 2*b^2 * scoreMean n (fun i => y i ^ 2) := by
  rw [← meanCombo]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (a*x i - b*y i)]

variable {X Y : Z → ℝ} {T W : ℕ → Ω → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {θ ψ : ℝ}

/-- Arbitrary fixed projection. No independence between the two estimation
errors is required. -/
theorem Expansion.combine (mu : ∀ i, Measurable (U i))
    (h : Expansion P μ U X T F θ) (g : Expansion P μ U Y W G ψ) (a b : ℝ) :
    Expansion P μ U (fun z => a*X z + b*Y z) (fun n t => a*T n t + b*W n t)
      (fun n i t => a*F n i t + b*G n i t) (a*θ+b*ψ) := by
  have mx := h.mx
  have my := g.mx
  have mt := h.mt
  have mw := g.mt
  have mf := h.mf
  have mg := g.mf
  refine ⟨by fun_prop,fun n => by fun_prop,fun n i => by fun_prop,
    (h.moment.const_mul a).add (g.moment.const_mul b),?_,?_,?_⟩
  · rw [integral_add ((h.moment.integrable (by norm_num)).const_mul _)
      ((g.moment.integrable (by norm_num)).const_mul _),integral_const_mul,integral_const_mul,
      h.center,g.center]
    ring
  · apply pairLimit h.linear g.linear (fun n => by unfold linearError scoreMean; fun_prop)
    filter_upwards with t
    intro k _ ht hw
    have lim := (ht.const_mul a).add (hw.const_mul b)
    rw [mul_zero,mul_zero,add_zero] at lim
    apply lim.congr
    intro j
    dsimp [linearError]
    rw [meanCombo]
    ring
  · unfold smallSquare
    apply pairLimit h.rows g.rows (fun n => by dsimp [scoreMean]; fun_prop)
    filter_upwards with t
    intro k _ hf hg
    have lim := (hf.const_mul (2*a^2)).add (hg.const_mul (2*b^2))
    rw [mul_zero,mul_zero,add_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun j => by dsimp [scoreMean]; positivity) (fun j => ?_)
    have le := squareCombo (k j) a b (fun i => F (k j) i t - X (U i t))
      (fun i => G (k j) i t - Y (U i t))
    refine le_trans (le_of_eq ?_) le
    congr 1
    funext i
    simp only [Function.comp_apply]
    ring

end
end CausalEconometrics.ATT
