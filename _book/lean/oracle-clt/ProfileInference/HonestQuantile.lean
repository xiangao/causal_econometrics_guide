import ProfileInference.HonestTail

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

open Set
theorem densityCont : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]
  fun_prop

theorem slice (x c : ℝ) : tail x - tail c = ∫ z in x..c, gaussianPDFReal 0 1 z := by
  have aux (a b : ℝ) (h : a ≤ b) :
      tail a - tail b = ∫ z in a..b, gaussianPDFReal 0 1 z := by
    rw [intervalIntegral.integral_of_le h]
    simpa using sub_eq_of_eq_add (tailSplit h 0)
  rcases le_total x c with h|h
  · exact aux x c h
  · rw [intervalIntegral.integral_symm, ← aux c x h, neg_sub]

theorem strictTail : StrictAnti tail := by
  intro x c h
  rw [← sub_pos,slice]
  exact intervalIntegral.integral_pos h densityCont.continuousOn
    (fun z _ => gaussianPDFReal_nonneg _ _ _) ⟨x,left_mem_Icc.mpr h.le,
      gaussianPDFReal_pos _ _ _ one_ne_zero⟩

theorem tailCont : Continuous tail := by
  have e : tail = fun c => tail 0 - ∫ z in (0:ℝ)..c, gaussianPDFReal 0 1 z := by
    funext c
    rw [← slice,sub_sub_cancel]
  rw [e]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun a b => densityCont.intervalIntegrable a b) 0)

theorem tailZero : Tendsto tail atTop (𝓝 0) := by
  have e : tail = fun x => ∫ z in Ioi x, gaussianPDFReal 0 1 z := by
    funext x
    simpa using shifted x 0
  rw [e]
  exact tendsto_integral_Ioi_zero tendsto_id

theorem tailPos (c : ℝ) : 0 < tail c :=
  lt_of_le_of_lt (tailNonneg (c+1)) (strictTail (by linarith : c < c+1))

theorem cutoffExists (p : ℝ) (hp : 0 < p) (hle : p ≤ 1/2) :
    ∃! c, 0 ≤ c ∧ tail c = p := by
  obtain ⟨u,hu,lt⟩ := ((eventually_ge_atTop (0:ℝ)).and (tailZero.eventually
    (gt_mem_nhds hp))).exists
  obtain ⟨c,hc,e⟩ := intermediate_value_Icc' hu tailCont.continuousOn
    (show p ∈ Icc (tail u) (tail 0) from ⟨lt.le,half.symm ▸ hle⟩)
  exact ⟨c,⟨hc.1,e⟩,fun _ hv => strictTail.injective (hv.2.trans e.symm)⟩

/-- Gaussian measure of a closed interval in terms of the two open tails. -/
theorem mass {l u : ℝ} (h : l ≤ u) :
    normal.real (Icc l u) = 1 - tail (-l) - tail u := by
  have disj : Disjoint (Iio l) (Ioi u) := by
    exact Set.disjoint_left.mpr (fun _ a b => (not_lt.mpr h) (lt_trans b a))
  have e := measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Icc (a:=l) (b:=u))
  change normal.real (Icc l u)ᶜ = normal.real univ - _ at e
  rw [show (Icc l u)ᶜ = Iio l ∪ Ioi u by ext x; simp only [mem_compl_iff,mem_Icc,mem_union,mem_Ioi,mem_Iio,not_and_or,not_le], measureReal_union disj measurableSet_Ioi
    (show normal _ ≠ ⊤ from measure_ne_top (gaussianReal 0 1) _) (show normal _ ≠ ⊤ from measure_ne_top (gaussianReal 0 1) _),
    reflect, show normal.real univ = 1 by simp [normal]] at e
  unfold tail normal at e ⊢
  linarith

end
end CausalEconometrics.Honest
