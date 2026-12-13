import ProfileInference.IPTWStep
import ProfileInference.GFormulaRecursion

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open GFormula
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {s : ℕ → Set Ω} {G : ℕ → MeasurableSpace Ω} {n : ℕ} {Y V : Ω → ℝ}

def finiteProducts (P : Measure Ω) (s : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω)
    (n : ℕ) (V : Ω → ℝ) :=
  ∀ t ≤ n, Integrable (raw P s G t * V) (path P s t)

/-- At every prefix, the inverse probability weighted potential
outcome has the same integral as at baseline. -/
theorem prefixMean (h : Plan P s G n Y V) (i : finiteProducts P s G n V)
    {t : ℕ} (ht : t ≤ n) :
    (∫ ω, (raw P s G t * V) ω ∂path P s t) = ∫ ω, V ω ∂P := by
  induction t with
  | zero =>
    have eq : raw P s G 0 = 1 := by ext; simp [raw]
    rw [eq,one_mul,path]
  | succ t ih =>
    have j := i _ ht
    rw [nextWeight,path] at j ⊢
    exact (cancel (h.sub (by omega)) (h.action t ht) (h.assign t ht) (h.overlap t ht)
      (observed h (by omega)) (h.outcome.mono_measure (subset P s t)) (i t (by omega))
      j).trans (ih (by omega))

def adjust (P : Measure Ω) (s : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω)
    (c : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  ∏ t ∈ range n, c t / propensity (path P s t) (G t) (s t) ω

theorem regime (h : Plan P s G n Y V) (i : finiteProducts P s G n V) (c : ℕ → ℝ) :
    (∫ ω, adjust P s G c n ω * Y ω ∂path P s n) =
      (∏ t ∈ range n, c t) * ∫ ω, V ω ∂P := by
  rw [← prefixMean h i (le_refl n),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.consistency] with ω e
  rw [adjust,stabilized,Pi.mul_apply,e,mul_assoc]

theorem unitPlan (h : Plan P s G n Y V) : Plan P s G n 1 1 := by
  refine ⟨h.action,h.nested,h.last,integrable_const _,EventuallyEq.rfl,?_,h.overlap⟩
  intro t ht
  unfold exchange propensity
  rw [show (1 : Ω → ℝ) = fun _ => 1 from rfl,condExp_const (h.sub (by omega))]
  exact Eventually.of_forall fun _ => (mul_one _).symm

theorem mass [IsProbabilityMeasure P] (h : Plan P s G n Y V)
    (i : finiteProducts P s G n 1) (c : ℕ → ℝ) :
    (∫ ω, adjust P s G c n ω ∂path P s n) = ∏ t ∈ range n, c t := by
  simpa using regime (unitPlan h) i c

theorem equivalent [IsProbabilityMeasure P] (h : Plan P s G n Y V)
    (i : finiteProducts P s G n V) (j : finiteProducts P s G n 1)
    (c : ℕ → ℝ) (p : ∀ t < n, 0 < c t) :
    (∫ ω, adjust P s G c n ω * Y ω ∂path P s n) /
    (∫ ω, adjust P s G c n ω ∂path P s n) =
      ∫ ω, iterate P s G n Y n ω ∂P := by
  rw [regime h i,mass h j,← h.data]
  exact mul_div_cancel_left₀ _ (prod_pos (fun t ht => p t (mem_range.mp ht))).ne'

end
end CausalEconometrics.IPTW
