import OracleCLT
import ProfileInference.ControlIVPopulation
import ProfileInference.ControlIVTest

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  [IsProbabilityMeasure P] (X : ℕ → Ω → S)

def avg (g : S → ℝ) (n : ℕ) (ω : Ω) :=
  (n:ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω)

def sample (g f : S → ℝ) (n : ℕ) (ω : Ω) :=
  avg X (g*f) n ω - avg X g n ω * avg X f n ω

variable (ind : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
include ind ident

omit [IsProbabilityMeasure P] in
theorem meanLimit (g : S → ℝ) (mg : Measurable g) (ig : Integrable (g ∘ X 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => avg X g n ω) atTop (𝓝 (∫ ω, g (X 0 ω) ∂P)) :=
  strong_law_ae (fun i => g ∘ X i) ig
    (fun _ _ ne => (ind.indepFun ne).comp mg mg) (fun i => (ident i).comp mg)

theorem sampleLimit {g f : S → ℝ} (mg : Measurable g) (mf : Measurable f)
    (ig : MemLp (g ∘ X 0) 2 P) (if' : MemLp (f ∘ X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sample X g f n ω) atTop (𝓝 cov[g ∘ X 0,f ∘ X 0; P]) := by
  rw [covariance_eq_sub ig if']
  filter_upwards [meanLimit X ind ident g mg (ig.integrable (by norm_num)),
    meanLimit X ind ident f mf (if'.integrable (by norm_num)),
    meanLimit X ind ident (g*f) (mg.mul mf) (ig.integrable_mul if')] with ω a b c
  exact c.sub (a.mul b)

def iv (z w y : S → ℝ) (n : ℕ) (ω : Ω) :=
  sample X z y n ω / sample X z w n ω

def control (z w y : S → ℝ) (n : ℕ) (ω : Ω) :=
  (sample X w y n ω - iv X z w y n ω * sample X w w n ω) /
    (sample X w w n ω - sample X z w n ω ^ 2 / sample X z z n ω)

/-- Intercepts are included through the centered sample moments. -/
theorem consistent {z w y : S → ℝ} (mz : Measurable z) (mw : Measurable w)
    (my : Measurable y) (hz : MemLp (z ∘ X 0) 2 P) (hw : MemLp (w ∘ X 0) 2 P)
    (hy : MemLp (y ∘ X 0) 2 P) (b : ℝ)
    (valid : cov[z ∘ X 0,y ∘ X 0; P] = b * cov[z ∘ X 0,w ∘ X 0; P])
    (rel : cov[z ∘ X 0,w ∘ X 0; P] ≠ 0) (zz : 0 < cov[z ∘ X 0,z ∘ X 0; P])
    (vv : 0 < cov[w ∘ X 0,w ∘ X 0; P] - cov[z ∘ X 0,w ∘ X 0; P]^2 /
      cov[z ∘ X 0,z ∘ X 0; P]) :
    ∀ᵐ ω ∂P, Tendsto (fun n => iv X z w y n ω) atTop (𝓝 b) ∧
      Tendsto (fun n => control X z w y n ω) atTop
        (𝓝 ((cov[w ∘ X 0,y ∘ X 0; P] - b * cov[w ∘ X 0,w ∘ X 0; P]) /
        (cov[w ∘ X 0,w ∘ X 0; P] - cov[z ∘ X 0,w ∘ X 0; P]^2 /
          cov[z ∘ X 0,z ∘ X 0; P]))) ∧
      (∀ᶠ n in atTop, sample X z w n ω ≠ 0 ∧ 0 < sample X z z n ω ∧
        0 < sample X w w n ω - sample X z w n ω ^ 2 / sample X z z n ω) := by
  filter_upwards [sampleLimit X ind ident mz mw hz hw,sampleLimit X ind ident mz my hz hy,
    sampleLimit X ind ident mz mz hz hz,sampleLimit X ind ident mw mw hw hw,
    sampleLimit X ind ident mw my hw hy] with ω a c d e f
  have t := c.div a rel
  rw [valid,mul_div_cancel_right₀ _ rel] at t
  have v := e.sub ((a.pow 2).div d zz.ne')
  exact ⟨t,(f.sub (t.mul e)).div v vv.ne',
    (a.eventually_ne rel).and ((d.eventually (lt_mem_nhds zz)).and
      (v.eventually (lt_mem_nhds vv)))⟩

end
end CausalEconometrics.ControlIV
