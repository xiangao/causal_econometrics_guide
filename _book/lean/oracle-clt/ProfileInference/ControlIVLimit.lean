import ProfileInference.ControlIVVariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  [IsProbabilityMeasure P] (X : ℕ → Ω → S)

def dfRatio (n : ℕ) := ((n:ℝ) - 2) / ((n:ℝ) - 3)

theorem dfRatioLimit : Tendsto dfRatio atTop (𝓝 1) := by
  have l : Tendsto (fun n : ℕ => (n:ℝ) - 3) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (b + 3))] with n hn
      exact le_sub_iff_add_le.mpr hn
  have t := (tendsto_const_nhds (x := (1:ℝ))).add l.inv_tendsto_atTop
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with n hn
  unfold dfRatio
  simp only [Pi.inv_apply]
  have h : (n:ℝ) - 3 ≠ 0 := ne_of_gt hn
  field_simp
  ring

/-- Limit of the ratio of estimated slope variances. In both regressions
the denominator H'H is the same. The residual sums and degrees differ. -/
theorem varianceLimit (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {z w y : S → ℝ} (mz : Measurable z) (mw : Measurable w)
    (my : Measurable y) (hz : MemLp (z ∘ X 0) 2 P) (hw : MemLp (w ∘ X 0) 2 P)
    (hy : MemLp (y ∘ X 0) 2 P)
    (zz : cov[z ∘ X 0,z ∘ X 0; P] = 1) (ww : cov[w ∘ X 0,w ∘ X 0; P] = 1)
    (zw : cov[z ∘ X 0,w ∘ X 0; P] = 0.64) (zy : cov[z ∘ X 0,y ∘ X 0; P] = 0.64)
    (wy : cov[w ∘ X 0,y ∘ X 0; P] = 1.36) (yy : cov[y ∘ X 0,y ∘ X 0; P] = 3.72) :
    ∀ᵐ ω ∂P, Tendsto (fun n => structMS X z w y n ω) atTop (𝓝 2) ∧
      Tendsto (fun n => augMS X z w y n ω) atTop (𝓝 (73/41)) ∧
      Tendsto (fun n => augMS X z w y n ω / structMS X z w y n ω * dfRatio n)
        atTop (𝓝 (73/82)) := by
  have cc := consistent X ind ident mz mw my hz hw hy 1 (by rw [zy,zw,one_mul])
    (by rw [zw]; norm_num) (by rw [zz]; norm_num) (by rw [ww,zw,zz]; norm_num)
  filter_upwards [cc,sampleLimit X ind ident mz mw hz hw,sampleLimit X ind ident mz mz hz hz,
    sampleLimit X ind ident mw mw hw hw,sampleLimit X ind ident mw my hw hy,
    sampleLimit X ind ident my my hy hy] with ω h a d e f g
  obtain ⟨b,r,_⟩ := h
  rw [zw] at a
  rw [zz] at d
  rw [ww] at e
  rw [wy] at f
  rw [yy] at g
  rw [wy,ww,zw,zz] at r
  have s := (g.sub (((tendsto_const_nhds (x := (2:ℝ))).mul b).mul f)).add ((b.pow 2).mul e)
  have l : Tendsto (fun n => structMS X z w y n ω) atTop (𝓝 2) := by
    norm_num at s
    exact s
  have t := l.sub ((r.pow 2).mul (e.sub ((a.pow 2).div d one_ne_zero)))
  have u : Tendsto (fun n => augMS X z w y n ω) atTop (𝓝 (73/41)) := by
    norm_num at t
    exact t
  refine ⟨l,u,?_⟩
  have q := (u.div l (by norm_num)).mul dfRatioLimit
  norm_num at q
  exact q

end
end CausalEconometrics.ControlIV
