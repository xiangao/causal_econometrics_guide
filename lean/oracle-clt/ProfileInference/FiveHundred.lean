import ProfileInference.Transfer

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

/-- R's default percentiles for the 500 refits in graph-to-estimate.qmd. -/
theorem lower500 (x : Fin 500 → ℝ) :
    type7 (1/40) x = blend 12 13 (19/40) x := by
  have h : ⌊((499:ℕ):ℝ) * (1/40)⌋₊ = 12 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

theorem upper500 (x : Fin 500 → ℝ) :
    type7 (39/40) x = blend (13:Fin 500).rev (12:Fin 500).rev (1-19/40) x := by
  have h : ⌊((499:ℕ):ℝ) * (39/40)⌋₊ = 486 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

def limit500 (μ : Measure ℝ) := 1 - 2 * miss μ (12:Fin 500) 13 (19/40)

theorem bounds500 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    limit500 μ ∈ Set.Icc (473/501) (475/501) := by
  have h := missBounds μ (i := (12:Fin 500)) (j := 13) (r := 19/40)
    (by decide) (by constructor <;> norm_num)
  norm_num [Set.mem_Icc] at h
  unfold limit500
  constructor <;> linarith [h.1,h.2]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {s : ℕ → ℝ} {θ : ℝ} {fit : ℕ → Ω → ℝ} {A : ℕ → Ω → Fin 500 → ℝ}

def Intervals500 (P : Measure Ω) (θ : ℝ) (A : ℕ → Ω → Fin 500 → ℝ) (μ : Measure ℝ) :=
  Tendsto (fun n => coverage P θ θ (fun ω => type7 (1/40) (A n ω))
    (fun ω => type7 (39/40) (A n ω))) atTop (𝓝 (limit500 μ)) ∧
  limit500 μ ∈ Set.Icc (473/501) (475/501) ∧
  Tendsto (fun n => coverage P θ θ (fun ω => order 12 (A n ω))
    (fun ω => order 487 (A n ω))) atTop (𝓝 (475/501))

theorem point500 (lo : BootstrapLaw P μ s θ fit A)
    (hi : BootstrapLaw P μ s (-θ) (-fit) (-A))
    (hs : ∀ᶠ n in atTop, 0 < s n) (meas : ∀ n, Measurable (A n)) :
    Intervals500 P θ A μ := by
  refine ⟨?_,bounds500 μ,?_⟩
  · simp_rw [lower500,upper500,limit500,two_mul]
    exact pointLimit lo hi hs hs meas (by decide) (by constructor <;> norm_num) (by decide)
  · have h := pointLimit lo hi hs hs meas (i := 12) (j := 12) (r := 0) le_rfl
      ⟨le_rfl,zero_le_one⟩ (by decide)
    have m := missBounds μ (i := (12:Fin 500)) (j := 12) (r := 0) le_rfl ⟨le_rfl,zero_le_one⟩
    norm_num [Set.mem_Icc] at m
    rw [m] at h
    norm_num [blend] at h ⊢
    exact h

end
end CausalEconometrics.FrontDoor
