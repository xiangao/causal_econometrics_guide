import ProfileInference.KMArea

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set ATT

theorem rectangle (x : Rows) (n : ℕ) (p : ∀ i < n, 0 ≤ x.w i)
    {a b : ℝ} (u : 0 ≤ a) (v : a ≤ b)
    (gap : ∀ i < n, x.y i ≤ a ∨ b ≤ x.y i) :
    area b (x.km n) = area a (x.km n) + (b-a)*x.km n a := by
  have h : Set.EqOn (x.km n) (fun _ => x.km n a) (Ico a b) := by
    intro t ht
    have eq : x.grid n t = x.grid n a := by
      ext y
      simp only [Rows.grid,mem_filter]
      refine ⟨fun e => ⟨e.1,?_⟩,fun e => ⟨e.1,e.2.trans ht.1⟩⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e.1
      exact (gap i (mem_range.mp hi)).resolve_right (not_le.mpr (e.2.trans_lt ht.2))
    exact congrArg (fun s => survival s (x.d n) (x.r n)) eq
  have i := finiteArea _ (curveMeas x n) (bounded x n p) b
  have j := finiteArea _ (curveMeas x n) (bounded x n p) a
  have k : Ico a b ⊆ Icc (0:ℝ) b := fun _ e => ⟨u.trans e.1,e.2.le⟩
  unfold area
  rw [integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ico,
    ← Ico_union_Ico_eq_Ico u v,setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (j.mono_set Ico_subset_Icc_self) (i.mono_set k),
    setIntegral_congr_fun measurableSet_Ico h,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr v)]

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω} {T C : Measure ℝ}
  [IsProbabilityMeasure T] [IsProbabilityMeasure C]
  {X Y W : Z → ℝ} {U : ℕ → Ω → Z} {τ : ℝ}

theorem rmst (data : Sample μ P U) (h : Model P T C X Y W) (p : 0 < pre C τ)
    (u : 0 ≤ τ) {v : ℕ → ℕ → Ω → ℝ} (fit : Learns μ U W v) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => area τ ((sample X Y U v ω n).km n))
      atTop (𝓝 (area τ (target T))) := by
  filter_upwards [consistency data h p fit,fit.positive] with ω lim w
  exact areaLimit w u lim

end
end CausalEconometrics.KM
