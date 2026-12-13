import ProfileInference.BartikControls

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]
variable (w : L → ℝ) (S : K → Vec L)

def mass (k : K) := ∑ i, w i * S k i
def columns (k : K) := scaleBy w (S k)

omit [Fintype K] in
theorem support (hw : ∀ i, 0 ≤ w i) (hs : ∀ k i, 0 ≤ S k i) :
    supported (columns w S) (mass w S) := by
  intro k
  have nn (i : L) (_ : i ∈ univ) := mul_nonneg (hw i) (hs k i)
  refine ⟨sum_nonneg nn,fun h => ?_⟩
  ext i
  have z := (sum_eq_zero_iff_of_nonneg nn).mp h i (mem_univ _)
  change Real.sqrt (w i) * S k i = 0
  rcases mul_eq_zero.mp z with l | r
  · simp [l]
  · simp [r]

theorem raw (hw : ∀ i, 0 ≤ w i) (U : Space L) (y r : Vec L)
    (fit : orth U (scaleBy w y) = scaleBy w r) (k : K) :
    cell U (columns w S) (mass w S) (scaleBy w y) k =
    (∑ i, w i * S k i * r i) / mass w S k := by
  change ⟪columns w S k,orth U (scaleBy w y)⟫ / _ = _
  rw [fit,PiLp.inner_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Real.inner_apply,columns,scaleBy]
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hw i)]
  ring

/-- With a shock intercept, it is the exposure to the whole set of
included industries that has to appear among the regional controls. -/
theorem intercept (U : Space L) (s : K → Vec L) (i : Vec K) (ones : ∀ k, i k = 1) :
    Linked U s (ℝ ∙ i) ↔ ∑ k, s k ∈ U := by
  constructor
  · intro h
    simpa [instrument,ones] using h i (Submodule.mem_span_singleton_self i)
  · intro h v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simpa [instrument,PiLp.smul_apply,ones,smul_sum] using U.smul_mem a h


end
end CausalEconometrics.Bartik
