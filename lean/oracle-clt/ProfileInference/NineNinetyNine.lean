import ProfileInference.Transfer

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

/-- R's default percentiles for the 999 refits in estimation.qmd. -/
theorem lower999 (x : Fin 999 → ℝ) :
    type7 (1/40) x = blend 24 25 (19/20) x := by
  have h : ⌊((998:ℕ):ℝ) * (1/40)⌋₊ = 24 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

theorem upper999 (x : Fin 999 → ℝ) :
    type7 (39/40) x = blend (25:Fin 999).rev (24:Fin 999).rev (1-19/20) x := by
  have h : ⌊((998:ℕ):ℝ) * (39/40)⌋₊ = 973 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold type7
  dsimp only
  simp only [h]
  norm_num

def limit999 (μ : Measure ℝ) := 1 - 2 * miss μ (24:Fin 999) 25 (19/20)

theorem bounds999 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    limit999 μ ∈ Set.Icc (948/1000) (95/100) := by
  have h := missBounds μ (i := (24:Fin 999)) (j := 25) (r := 19/20)
    (by decide) (by constructor <;> norm_num)
  norm_num [Set.mem_Icc] at h
  unfold limit999
  constructor <;> linarith [h.1,h.2]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {s : ℕ → ℝ} {θ : ℝ} {fit : ℕ → Ω → ℝ} {A : ℕ → Ω → Fin 999 → ℝ}

def Intervals999 (P : Measure Ω) (θ : ℝ) (A : ℕ → Ω → Fin 999 → ℝ) (μ : Measure ℝ) :=
  Tendsto (fun n => coverage P θ θ (fun ω => type7 (1/40) (A n ω))
    (fun ω => type7 (39/40) (A n ω))) atTop (𝓝 (limit999 μ)) ∧
  limit999 μ ∈ Set.Icc (948/1000) (95/100) ∧
  Tendsto (fun n => coverage P θ θ (fun ω => order 24 (A n ω))
    (fun ω => order 974 (A n ω))) atTop (𝓝 (95/100))

theorem point999 (lo : BootstrapLaw P μ s θ fit A)
    (hi : BootstrapLaw P μ s (-θ) (-fit) (-A))
    (hs : ∀ᶠ n in atTop, 0 < s n) (meas : ∀ n, Measurable (A n)) :
    Intervals999 P θ A μ := by
  refine ⟨?_,bounds999 μ,?_⟩
  · simp_rw [lower999,upper999,limit999,two_mul]
    exact pointLimit lo hi hs hs meas (by decide) (by constructor <;> norm_num) (by decide)
  · have h := pointLimit lo hi hs hs meas (i := 24) (j := 24) (r := 0) le_rfl
      ⟨le_rfl,zero_le_one⟩ (by decide)
    have m := missBounds μ (i := (24:Fin 999)) (j := 24) (r := 0) le_rfl ⟨le_rfl,zero_le_one⟩
    norm_num [Set.mem_Icc] at m
    rw [m] at h
    norm_num [blend] at h ⊢
    exact h

variable {I : Type*} [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {F : (I → ℝ) → ℝ} {G : ℕ → (I → ℝ) → ℝ}

omit [IsProbabilityMeasure P] in
theorem UniformSeeds.drawMeas (h : UniformSeeds P U) (p : I → ℝ)
    (G : ℕ → (I → ℝ) → ℝ) (B n : ℕ) : Measurable (draws B U p G n) := by
  apply Measurable.of_eval
  intro j
  have m : Measurable (fun z : Ω × (Fin B → Ω) => table U p n z.1) :=
    (h.tableMeas p n).comp measurable_fst
  have ms : Measurable (fun z : Ω × (Fin B → Ω) => table U (table U p n z.1) n (z.2 j)) :=
    (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
      categoryMeas m ((h.meas i).comp ((measurable_pi_apply j).comp measurable_snd))).const_smul
        (n:ℝ)⁻¹
  exact tableStatistic ms (fun _ => tableRational _ _ _ _) (G n)

/-- A numerical refit can replace the smooth functional if its difference
vanishes on the root-n scale along converging sampling distributions. -/
theorem Negligible.intervals999 (near : Negligible P U p (fun n q => G n q - F q))
    (h : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p)
    (pos : spread P U (category p) (fderiv ℝ F p) ≠ 0) :
    Intervals999 (repeated P 999) (F p) (draws 999 U p G)
      (gaussianReal 0 (spread P U (category p) (fderiv ℝ F p))) := by
  have lo := near.experiment h hp df 999
  have hi := near.neg.experiment h hp df.neg 999
  have eq : spread P U (category p) (fderiv ℝ (-F) p) =
      spread P U (category p) (fderiv ℝ F p) := by
    rw [fderiv_neg]
    exact congrArg Real.toNNReal (variance_neg (μ := P)
      (X := fun ω => fderiv ℝ F p (category p (U 0 ω))))
  rw [eq] at hi
  have := nullSingletonClass_gaussianReal (μ := 0) pos
  apply point999 lo hi _ (h.drawMeas p G 999)
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold root
  positivity

theorem smooth999 (h : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p)
    (pos : spread P U (category p) (fderiv ℝ F p) ≠ 0) :
    Intervals999 (repeated P 999) (F p) (samples 999 U p F)
      (gaussianReal 0 (spread P U (category p) (fderiv ℝ F p))) := by
  apply Negligible.intervals999 (G := fun _ => F) _ h hp df pos
  intro q _ _
  simp only [sub_self,mul_zero]
  exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall fun _ => tendsto_const_nhds)

end
end CausalEconometrics.Bootstrap
