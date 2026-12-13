import ProfileInference.RichIVCompliers
import ProfileInference.RichIVFitted

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {X : ℕ → Ω → S} {p : S → ℝ} {c : ℝ}

structure Sampling (X : ℕ → Ω → S) (P : Measure Ω) (Q : Measure S) : Prop where
  ind : iIndepFun X P
  law : ∀ i, HasLaw (X i) Q P

/-- The predictions may use the whole sample. The empirical error
condition is evaluated on the same rows used for the IV estimate. -/
structure Prediction (X : ℕ → Ω → S) (P : Measure Ω) (p : S → ℝ)
    (q : ℕ → ℕ → Ω → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  truth : ∀ s, p s ∈ Set.Icc c (1-c)
  clip : ∀ᵐ ω ∂P, ∀ n, ∀ i ∈ range n, q n i ω ∈ Set.Icc c (1-c)
  rate : ∀ᵐ ω ∂P, Tendsto (fun n => rms n (fun i => q n i ω - p (X i ω))) atTop (𝓝 0)

namespace Sampling
variable (s : Sampling X P Q)
include s

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
theorem ll (g : S → ℝ) (mg : Measurable g) (ig : Integrable g Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => mean n (fun i => g (X i ω))) atTop (𝓝 (∫ t, g t ∂Q)) := by
  have a := strong_law_ae (fun i => g ∘ X i) ((s.law 0).integrable_comp ig)
    (fun i j ne => (s.ind.indepFun ne).comp mg mg)
    (fun i => ((s.law i).identDistrib (s.law 0)).comp mg)
  rw [← (s.law 0).integral_comp ig.aestronglyMeasurable]
  simpa only [mean,div_eq_inv_mul,smul_eq_mul,Function.comp_apply] using a

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem limit {z : S → Bool} {y : S → ℝ} {q : ℕ → ℕ → Ω → ℝ}
    (h : Prediction X P p q c) (mz : Measurable z) (mp : Measurable p)
    (my : Measurable y) (iy : MemLp y 2 Q) (iw : MemLp (inverse z p) 2 Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => weighted n (fun i => z (X i ω))
      (fun i => q n i ω) (fun i => y (X i ω))) atTop (𝓝 (moment Q (inverse z p) y)) := by
  have mw : Measurable (inverse z p) :=
    Measurable.ite (onArm mz true) (measurable_const.div mp)
      (measurable_const.div (measurable_const.sub mp)).neg
  filter_upwards [h.clip,h.rate,s.ll (inverse z p * y) (mw.mul my) (iw.integrable_mul iy),
    s.ll (fun t => y t ^ 2) (my.pow_const 2) iy.integrable_sq] with ω b r oracle second
  exact plugIn (fun i => z (X i ω)) (fun i => p (X i ω)) (fun i => y (X i ω))
    (fun n i => q n i ω) h.pos (fun i => h.truth _) b r second oracle

end Sampling

end
end CausalEconometrics.RichIV
