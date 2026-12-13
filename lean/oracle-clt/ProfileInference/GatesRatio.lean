import ProfileInference.GatesLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}
variable {S τ : Z → ℝ} {A B : Tail μ S τ}
namespace Selection
variable (L : Selection P A) (H : Selection P B)

def mass (n : ℕ) (t : Ω) := avg H.flag n t - avg L.flag n t

def reported (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  (H.total F n t-L.total F n t) / mass L H n t

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem subsetMean (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :
    reported L H F n t =
      (∑ i ∈ Finset.range n, (H.flag n i t-L.flag n i t)*F n i t) /
        (∑ i ∈ Finset.range n, (H.flag n i t-L.flag n i t)) := by
  simp only [reported,mass,total,avg,scoreMean,sub_mul,Finset.sum_sub_distrib,← sub_div]
  by_cases hn : n = 0
  · simp [hn]
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

omit [IsProbabilityMeasure μ] in
theorem massRate :
    TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n * (mass L H n t - (B.p-A.p))) atTop 0 := by
  have l := L.avgMeas
  have h := H.avgMeas
  apply pairLimit L.calibration H.calibration (fun _ => by unfold mass; fun_prop)
  filter_upwards with t
  intro k _ hl hh
  have x := hh.sub hl
  rw [sub_zero] at x
  apply x.congr
  intro j
  unfold mass
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem reportMeas (mf : ∀ n i, Measurable (F n i)) (n : ℕ) :
    Measurable (reported L H F n) := by
  have ml := L.mf
  have mh := H.mf
  unfold reported mass total avg scoreMean
  fun_prop

variable {L H}

omit [IsProbabilityMeasure μ] in
theorem rounding (s : Sample P μ U) (pos : A.p < B.p)
    (e : Expansion P μ U (score A B) (group L H F) (rows L H F) (effect A B))
    (mf : ∀ n i, Measurable (F n i)) :
    TendstoInMeasure P (fun (n : ℕ) t =>
      Real.sqrt n * (reported L H F n t - group L H F n t)) atTop 0 := by
  have d := sub_pos.mpr pos
  have mg := e.mt
  have mr := reportMeas L H mf
  have gc : TendstoInMeasure P (fun n t => group L H F n t - effect A B) atTop 0 := by
    simpa only [tendstoInMeasure_iff_dist,Real.dist_eq,Pi.zero_apply,sub_zero] using
      PLR.expansionConsistent s e
  apply pairLimit (massRate L H) gc (fun _ => by fun_prop)
  filter_upwards with t
  intro k top hm hg
  have m : Tendsto (fun j => mass L H (k j) t) atTop (𝓝 (B.p-A.p)) := by
    have z := (hm.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp top))).add_const (B.p-A.p)
    rw [zero_add] at z
    apply z.congr'
    filter_upwards [top.eventually (eventually_gt_atTop 0)] with j hj
    change 0 < k j at hj
    simp only [Function.comp_apply]
    rw [mul_div_cancel_left₀ _ (by positivity : Real.sqrt (k j) ≠ 0),sub_add_cancel]
  have g := hg.add_const (effect A B)
  simp only [zero_add,sub_add_cancel] at g
  have z := (g.neg.mul hm).div m d.ne'
  rw [mul_zero,zero_div] at z
  apply z.congr'
  filter_upwards [m.eventually_ne d.ne'] with j hj
  change mass L H (k j) t ≠ 0 at hj
  simp only [Pi.div_apply]
  unfold group reported
  field_simp [d.ne',hj]
  ring

theorem reportedExpansion (s : Sample P μ U) (pos : A.p < B.p)
    (a : L.Accuracy U F) (b : H.Accuracy U F) :
    Expansion P μ U (score A B) (reported L H F) (rows L H F) (effect A B) := by
  have e := groupExpansion s a b
  have mr := reportMeas L H a.meas
  have mu := s.meas
  have mi := e.mx
  refine ⟨e.mx,mr,e.mf,e.moment,e.center,?_,e.rows⟩
  apply pairLimit (rounding s pos e a.meas) e.linear (fun _ => by
    unfold linearError scoreMean; fun_prop)
  filter_upwards with t
  intro k _ hr he
  have z := hr.add he
  rw [add_zero] at z
  apply z.congr
  intro j
  unfold linearError
  ring

end Selection

end
end CausalEconometrics.Gates
