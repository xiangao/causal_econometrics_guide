import OracleCLT
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

/-- The first outcome does not depend on the assigned intervention.
z.1 is the chosen dose, z.2 the remaining heterogeneity. -/
structure Study (Ω : Type) [MeasurableSpace Ω] where
  K : Kernel ℝ Ω
  markov : IsMarkovKernel K
  pre : ℝ × Ω → ℝ
  post : ℝ → ℝ × Ω → ℝ

attribute [instance] Study.markov

abbrev Record := ℝ × ℝ × ℝ
def diff (z : Record) := z.2.2 - z.2.1
def mass (L : Measure Record) := L.map Prod.fst
def moment (L : Measure Record) (s : Set ℝ) :=
  ∫ z in Prod.fst ⁻¹' s, diff z ∂L
def localMean (L : Measure Record) (s : Set ℝ) := moment L s / (mass L).real s
def control (L : Measure Record) := localMean L {0}

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

namespace Study
variable (M)

def record (z : ℝ × Ω) : Record := (z.1, M.pre z, M.post z.1 z)
def law (μ : Measure ℝ) := (μ ⊗ₘ M.K).map M.record
def change (d : ℝ) (z : ℝ × Ω) := M.post d z - M.pre z
def realized (z : ℝ × Ω) := M.change z.1 z
def path (d g : ℝ) := ∫ u, M.change d (g,u) ∂M.K g
def own (g : ℝ) := M.path g g
def att (d g : ℝ) := M.path d g - M.path 0 g

structure Regular (μ : Measure ℝ) : Prop where
  meas : Measurable M.record
  actual : Integrable M.realized (μ ⊗ₘ M.K)
  fixed : ∀ d, Integrable (M.change d) (μ ⊗ₘ M.K)

variable {M}

omit [IsProbabilityMeasure μ] in
theorem Regular.marginal [SFinite μ] (h : M.Regular μ) : mass (M.law μ) = μ := by
  unfold mass law
  rw [Measure.map_map measurable_fst h.meas]
  exact Measure.fst_compProd μ M.K

theorem Regular.group (h : M.Regular μ) {s : Set ℝ} (hs : MeasurableSet s) :
    moment (M.law μ) s = ∫ g in s, M.own g ∂μ := by
  have md : Measurable diff := by unfold diff; fun_prop
  unfold moment law
  rw [setIntegral_map (measurable_fst hs) md.aestronglyMeasurable h.meas.aemeasurable]
  have e : M.record ⁻¹' (Prod.fst ⁻¹' s) = s ×ˢ (univ : Set Ω) := by
    ext z; simp [record]
  rw [e]
  change (∫ z in s ×ˢ univ, M.realized z ∂(μ ⊗ₘ M.K)) = _
  rw [Measure.setIntegral_compProd hs MeasurableSet.univ h.actual.integrableOn]
  simp only [Measure.restrict_univ]
  rfl

theorem Regular.average (h : M.Regular μ) {s : Set ℝ} (hs : MeasurableSet s) :
    localMean (M.law μ) s = (∫ g in s, M.own g ∂μ) / μ.real s := by
  rw [localMean,h.group hs,h.marginal]

theorem integralPath {f : ℝ × Ω → ℝ} (hf : Integrable f (μ ⊗ₘ M.K)) :
    Integrable (fun g => ∫ u, f (g,u) ∂M.K g) μ := by
  rw [Measure.compProd] at hf
  simpa only [Kernel.const_apply,Kernel.prodMkLeft_apply] using hf.integral_compProd

theorem Regular.ownInt (h : M.Regular μ) : Integrable M.own μ := integralPath h.actual

theorem Regular.pathInt (h : M.Regular μ) (d : ℝ) : Integrable (M.path d) μ :=
  integralPath (h.fixed d)

theorem Regular.effect (h : M.Regular μ) (d : ℝ) :
    ∀ᵐ g ∂μ, M.att d g = ∫ u, M.post d (g,u) - M.post 0 (g,u) ∂M.K g := by
  have hi (t) := ((Measure.integrable_compProd_iff
    (h.fixed t).aestronglyMeasurable).mp (h.fixed t)).1
  filter_upwards [hi d,hi 0] with g hd hz
  unfold att path
  rw [← integral_sub hd hz]
  simp [change]
end Study

end
end CausalEconometrics.ContinuousDiD
