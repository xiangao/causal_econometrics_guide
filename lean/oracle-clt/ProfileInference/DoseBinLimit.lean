import ProfileInference.DoseBin

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ξ : Type} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {L : Measure Record} {X : ℕ → Ξ → Record}

def second (L : Measure Record) (S : Set ℝ) :=
  ∫ z in Prod.fst ⁻¹' S, (diff z)^2 ∂L

theorem Sample.binLimit [IsFiniteMeasure L] (s : Sample P L X) (lp : MemLp diff 2 L)
    {S : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (S n))
    (large : Tendsto (fun n : ℕ => n * freq L (S n)) atTop atTop)
    {C c : ℝ} (bound : ∀ᶠ n in atTop, second L (S n) ≤ C * freq L (S n))
    (lim : Tendsto (fun n => localMean L (S n)) atTop (𝓝 c)) :
    TendstoInMeasure P (fun n => bin X (S n) n) atTop (fun _ => c) := by
  have num := s.scaled hs large (by unfold diff; fun_prop) lp bound lim
  have den := s.scaled hs large (f := fun _ => 1) measurable_const (memLp_const _)
    (C := 1) (c := 1) (by
      filter_upwards with n
      simp [freqEq L (hs n)]) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [large.eventually (eventually_gt_atTop 0)] with n hn
      have hp : freq L (S n) ≠ 0 := right_ne_zero_of_mul hn.ne'
      rw [setIntegral_const,smul_eq_mul,mul_one,← freqEq L (hs n),div_self hp])
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (s.measBin (hs n) n).aestronglyMeasurable)).mpr
  intro k hk
  obtain ⟨j,hj,a⟩ := (num.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨l,hl,b⟩ := (den.comp (hk.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨j ∘ l,hj.comp hl,?_⟩
  filter_upwards [a,b] with ω ha hb
  have e := (ha.comp hl.tendsto_atTop).div hb one_ne_zero
  simp only [div_one] at e
  apply e.congr'
  filter_upwards [(large.comp (hk.comp (hj.comp hl)).tendsto_atTop).eventually
    (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply,Function.comp_apply,bin] at hi ⊢
  rw [div_div_div_cancel_right₀ hi.ne']

theorem Sample.fixed [IsFiniteMeasure L] (s : Sample P L X) (lp : MemLp diff 2 L)
    {S : Set ℝ} (hs : MeasurableSet S) (hp : 0 < freq L S) :
    TendstoInMeasure P (bin X S) atTop (fun _ => localMean L S) := by
  exact s.binLimit lp (S := fun _ => S) (fun _ => hs)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
    (C := second L S / freq L S)
    (Eventually.of_forall fun _ => by rw [div_mul_cancel₀ _ hp.ne'])
    tendsto_const_nhds

end
end CausalEconometrics.ContinuousDiD
