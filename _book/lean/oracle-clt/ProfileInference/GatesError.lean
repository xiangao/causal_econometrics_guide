import ProfileInference.OOBInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

def scale (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) := Real.sqrt n * avg F n t

def square (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => (F n i t)^2)

/-- Errors allowed in an influence row and its empirical mean. -/
structure Small (P : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ n i, Measurable (F n i)
  first : TendstoInMeasure P (scale F) atTop 0
  second : TendstoInMeasure P (square F) atTop 0

theorem Small.add (h : Small P F) (g : Small P J) :
    Small P (fun n i t => F n i t + J n i t) := by
  have mf := h.meas
  have mg := g.meas
  refine ⟨fun n i => (mf n i).add (mg n i),?_,?_⟩
  · apply pairLimit h.first g.first (fun n => by unfold scale avg scoreMean; fun_prop)
    filter_upwards with t
    intro k _ hf hg
    have sum := hf.add hg
    rw [add_zero] at sum
    apply sum.congr
    intro j
    simp only [scale,avg,scoreMean,Finset.sum_add_distrib,add_div,mul_add]
  apply pairLimit h.second g.second (fun n => by unfold square scoreMean; fun_prop)
  filter_upwards with t
  intro k _ hf hg
  have lim := (hf.const_mul 2).add (hg.const_mul 2)
  rw [mul_zero,add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => by dsimp [square,scoreMean]; positivity) (fun j => ?_)
  simpa only [one_mul,one_pow,mul_one,square] using
    squareCombo (k j) 1 1 (fun i => F (k j) i t) (fun i => J (k j) i t)

omit [IsProbabilityMeasure P] in
theorem squeeze {X Y : ℕ → Ω → ℝ} (h : TendstoInMeasure P X atTop 0)
    (le : ∀ n t, |Y n t| ≤ X n t) : TendstoInMeasure P Y atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε pos)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro t
  simp only [Set.mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero]
  exact fun a => (a.trans (le n t)).trans (le_abs_self _)

omit [MeasurableSpace Ω] in
theorem squareAbs (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :
    square F n t ≤ (Real.sqrt n * scoreMean n (fun i => |F n i t|))^2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
    (fun i _ => abs_nonneg (F n i t))
  simp only [sq_abs] at h
  rw [square,scoreMean,scoreMean,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow]
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  exact h

theorem ofAbsolute (mf : ∀ n i, Measurable (F n i))
    (h : TendstoInMeasure P (fun (n : ℕ) t =>
      Real.sqrt n * scoreMean n (fun i => |F n i t|)) atTop 0) : Small P F := by
  refine ⟨mf,squeeze h ?_,?_⟩
  · intro n t
    rw [scale,avg,scoreMean,scoreMean,abs_mul,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  apply pairLimit h h (fun n => by unfold square scoreMean; fun_prop)
  filter_upwards with t
  intro k _ a _
  have up := a.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun _ => by unfold square scoreMean; positivity) (fun j => squareAbs F _ _)

end
end CausalEconometrics.Gates
