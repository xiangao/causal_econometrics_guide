import ProfileInference.StackedRate
import ProfileInference.NumericalWald
import ProfileInference.RefitRule

open Filter MeasureTheory
open scoped Topology Classical
namespace CausalEconometrics.Stacked
open Regression Bootstrap
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {a p y : I → ℝ} {w : Bool}
    {r : Solver I J K}

theorem normalZero {q e : I → ℝ} (y : I → ℝ)
    (rank : (IPWRA.gram x (weights w q a e)).IsInvertible) :
    normal w x q a y e (solve x y (weights w q a e) 0) = 0 := by
  unfold normal solve
  rw [add_zero,sub_eq_zero]
  exact (rank.inverse_apply_eq.mp rfl).symm

variable [LinearOrder J]

def fallback (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (n : ℕ) (q : I → ℝ) : Coefs J K :=
  let b := LogisticSteps.fit z a q (tolerance n)
  let e := ProfileInference.prob z b
  (b,solve x y (weights w q a e) 0,solve x y (weights w q (1-a) (1-e)) 0)

/-- Start with any proposed triple. Keep it if all three equations pass.
Otherwise use finite logistic descent and solve both normal equations. -/
def checked (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (r : Solver I J K) (n : ℕ) (q : I → ℝ) : Coefs J K :=
  if errorSize w z x a y r n q ≤ tolerance n then r n q else fallback w z x a y n q

theorem keep {q : I → ℝ} {n : ℕ} (pass : errorSize w z x a y r n q ≤ tolerance n) :
    checked w z x a y r n q = r n q := ite_eq_left pass

theorem Regular.accurate (h : Regular w z x a p) (y : I → ℝ)
    {q : ℕ → I → ℝ} {k : ℕ → ℕ} (lim : Tendsto q atTop (𝓝 p)) (inc : StrictMono k)
    (r : Solver I J K) :
    ∀ᶠ i in atTop, errorSize w z x a y (checked w z x a y r) (k i) (q i) ≤ tolerance (k i) := by
  let b := fun i => LogisticSteps.fit z a (q i) (tolerance (k i))
  let u := fun i => score z a (q i,b i)
  have nn : ∀ᶠ i in atTop, ∀ j, 0 < q i j :=
    eventually_all.mpr fun j => ((continuous_apply j).continuousAt.tendsto.comp lim).eventually
      (lt_mem_nhds (h.positive j))
  have ok : ∀ᶠ i in atTop, ‖u i‖ ≤ tolerance (k i) :=
    nn.mono fun i hi => LogisticSteps.accurate z h.binary (fun j => (hi j).le) (tolerancePos _)
  have small : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm' ok ((ProfileInference.unscale diverges toleranceRate).comp inc.tendsto_atTop)
  have d : Tendsto (fun i => (u i,(0 : (K → ℝ) × (K → ℝ)))) atTop (𝓝 0) :=
    small.prodMk_nhds tendsto_const_nhds
  filter_upwards [ok,(lim.prodMk_nhds d).eventually (h.properties y).2.2] with i hi ranks
  by_cases pass : errorSize w z x a y r (k i) (q i) ≤ tolerance (k i)
  · unfold errorSize
    rw [keep pass]
    exact pass
  obtain ⟨t,c⟩ := ranks.1 (b i) rfl
  have eq : residual w z x a y (q i) (fallback w z x a y (k i) (q i)) = (u i,0,0) :=
    Prod.ext rfl (Prod.ext (normalZero y t) (normalZero y c))
  unfold errorSize
  rw [checked,ite_eq_right pass,eq]
  simpa [Prod.norm_def] using hi

variable {Ω : Type*} [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}

theorem Regular.precision (h : Regular w z x a p)
    (sample : UniformSeeds P U) (hp : Weights p) (y : I → ℝ) (r : Solver I J K) :
    Negligible P U p (errorSize w z x a y (checked w z x a y r)) := by
  have zero : Negligible P U p (fun _ _ => 0) := by
    intro q _ _
    simp only [mul_zero]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  apply zero.transfer sample hp
  intro k q inc lim _
  apply squeeze_zero_norm' _ (toleranceRate.comp inc.tendsto_atTop)
  filter_upwards [h.accurate y lim inc r] with i hi
  have nn : 0 ≤ root (k i) := Real.sqrt_nonneg _
  unfold errorSize
  rw [Real.norm_of_nonneg (mul_nonneg nn (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left hi nn

omit [LinearOrder J] in
theorem Regular.inference (h : Regular w z x a p)
    (sample : UniformSeeds P U) (hp : Weights p)
    (small : Negligible P U p (errorSize w z x a y r))
    (pos : 0 < deltaVariance (exactEffect w z x a y) p) :
    NumericalInference P U p (result w z x a y r) (varianceAt w z x a y r)
      (exactEffect w z x a y p) (deltaVariance (exactEffect w z x a y) p) :=
  (h.close sample hp small).inference sample hp (h.smooth y) (h.consistent sample hp small) pos

end
end CausalEconometrics.Stacked
