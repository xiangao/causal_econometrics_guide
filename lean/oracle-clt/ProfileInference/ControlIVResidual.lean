import ProfileInference.ControlIVLimit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  [IsProbabilityMeasure P] (X : ℕ → Ω → S)

def predicted (z w : S → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :=
  avg X w n ω + sample X z w n ω / sample X z z n ω * (x - avg X z n ω)

omit [MeasurableSpace Ω] [MeasurableSpace S] in
theorem predictionFit (z w : S → ℝ) (n : ℕ) (ω : Ω)
    (pos : 0 < sample X z z n ω) (j : Fin n) :
    predicted X z w n ω (z (X j.val ω)) =
      ((augment (ℝ ∙ ones n) (col X n ω z)).starProjection (col X n ω w)) j := by
  have hi : ones n ≠ 0 := by
    intro e
    have a := onesNorm n
    rw [e,norm_zero,zero_pow (by decide)] at a
    have : 0 < n := Nat.zero_lt_of_lt j.isLt
    exact (by positivity : (n:ℝ) ≠ 0) a.symm
  have hz : center (ones n) (col X n ω z) ≠ 0 := by
    rw [← rows,crossSelf _ _ _ hi] at pos
    intro he
    simp [he] at pos
  have p := crossStage (ones n) (col X n ω z) (col X n ω w) n hi hz
  rw [rows,rows] at p
  rw [firstProjection _ _ _ hi hz,fittedW,(eq_div_iff pos.ne').mpr p,center,
    colMean,colMean]
  simp [ones,col,predicted]

/-- If the population conditional mean is affine, the fitted residual
converges to the conditional-mean disturbance at every fixed observation.
The limit of the affine fit itself does not require linearity. -/
theorem residualLimit (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {z w : S → ℝ} (mz : Measurable z) (mw : Measurable w)
    (hz : MemLp (z ∘ X 0) 2 P) (hw : MemLp (w ∘ X 0) 2 P)
    (zz : 0 < cov[z ∘ X 0,z ∘ X 0; P]) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto
      (fun n => w (X j ω) - predicted X z w n ω (z (X j ω))) atTop
      (𝓝 (w (X j ω) - ((∫ s, w (X 0 s) ∂P) +
        cov[z ∘ X 0,w ∘ X 0; P] / cov[z ∘ X 0,z ∘ X 0; P] *
          (z (X j ω) - (∫ s, z (X 0 s) ∂P))))) := by
  filter_upwards [sampleLimit X ind ident mz mw hz hw,sampleLimit X ind ident mz mz hz hz,
    meanLimit X ind ident z mz (hz.integrable (by norm_num)),
    meanLimit X ind ident w mw (hw.integrable (by norm_num))] with ω a b c d
  intro j
  exact tendsto_const_nhds.sub (d.add ((a.div b zz.ne').mul (tendsto_const_nhds.sub c)))

end
end CausalEconometrics.ControlIV
