import ProfileInference.EntropyNumerical
import ProfileInference.ApproximateHC

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Entropy
open Bootstrap
noncomputable section

variable {I J H Ω : Type*} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {x : I → J → ℝ} {a y p : I → ℝ} {r : Solver I J}
    {f : I → H} {m₀ m₁ : H → ℝ}

def Covers (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ)
    (A V : ℕ → (I → ℝ) → ℝ) (θ : ℕ → Ω → ℝ) (c d : ℝ) :=
  let T := fun n => fitted U p (A n) n
  let se := numericalSE U p V
  Tendsto (fun n => P {ω | θ n ω ∈ Set.Icc (T n ω - c * se n ω)
    (T n ω + c * se n ω)}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-d) d)))

/-- A check on the actual score suffices. No convergence criterion on
the change in the objective or coefficients is needed. -/
theorem precisionFromCheck (sample : UniformSeeds P U) (hp : Weights p)
    (check : ∀ q : ℕ → I → ℝ, Tendsto q atTop (𝓝 p) →
      ∀ᶠ n in atTop, ‖imbalance x a r n (q n)‖ ≤ (root n)⁻¹) :
    Precision P U x a p r := by
  apply tendstoInMeasure_of_tendsto_ae (fun n => (tableStatistic (sample.tableMeas p n)
    (tableRational U p n) (fun q => root n * ‖imbalance x a r n q‖^2)).aestronglyMeasurable)
  filter_upwards [sample.law hp] with ω law
  have top : Tendsto root atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ top.inv_tendsto_atTop
  filter_upwards [check _ law,top.eventually (eventually_gt_atTop 0)] with n hn hn0
  change ‖root n * ‖imbalance x a r n (table U p n ω)‖^2‖ ≤ (root n)⁻¹
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hn0.le).trans ?_
  rw [sq,← mul_assoc,mul_inv_cancel₀ hn0.ne',one_mul]

/-- Both limiting coverage probabilities for a fixed population ATT. -/
theorem numericalPopulation (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀ ∨ LogOdds f z a p)
    (small : Precision P U (z ∘ f) a p r)
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    let θ := fun (_ : ℕ) (_ : Ω) => target f a y m₀ p
    let A := estimate (z ∘ f) a y r
    let V := fullVariance (z ∘ f) a y p
    let W := fixedVariance (z ∘ f) a y p
    Covers P U p A (variance true (z ∘ f) a y r) θ c c ∧
    Covers P U p A (variance false (z ∘ f) a y r) θ c (c * (Real.sqrt W / Real.sqrt V)) := by
  intro θ A V W
  have eq : V = deltaVariance (effect (z ∘ f) a y) p := (h.varianceEq y).eq_of_nhds
  have vp : 0 < V := add_pos_of_pos_of_nonneg pos (Finset.sum_nonneg
    (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _)))
  have close := h.accurate sample hp small y
  have full := sample.approximateHC hp (h.smoothEffect y) close
    (h.consistent sample hp small y true) vp (eq ▸ vp) hc
  have fixed := sample.approximateHC hp (h.smoothEffect y) close
    (h.consistent sample hp small y false) pos (eq ▸ vp) hc
  simp only [limitVariance,ite_true,Bool.false_eq_true,ite_false] at full fixed
  rw [← eq,h.identify means correct,div_self (Real.sqrt_pos.mpr vp).ne',mul_one] at full
  rw [← eq,h.identify means correct] at fixed
  exact ⟨full,fixed⟩

/-- The working variance is appropriate for the average conditional
contrast evaluated on the sample's treated covariates under both models. -/
theorem numericalRows (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (tr : IPWRA.CellMeans f a y p m₁) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₁ ∧ IPWRA.Includes z m₀)
    (small : Precision P U (z ∘ f) a p r)
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    Covers P U p (estimate (z ∘ f) a y r) (variance false (z ∘ f) a y r)
      (fitted U p (rowTarget a (fun i => m₁ (f i) - m₀ (f i)))) c c := by
  let x := z ∘ f
  let g := gap x a y (tilt x a) p
  let err := fun n q => estimate x a y r n q - rowTarget a g q
  have yes := tr.predict h.treated.fit (s := fun u => (odds z 0 u)⁻¹)
    (fun _ => rfl) correct.1
  have no := co.predict (h.controls h.localFit.1 rfl).fit
    (s := fun u => (odds z (tilt x a p) u)⁻¹) (fun _ => rfl) correct.2
  have eq : g = fun i => m₁ (f i) - m₀ (f i) := by
    funext i
    exact congrArg₂ (· - ·) (yes i) (no i)
  have close : TendstoInMeasure P (fun n ω => root n *
      (err n (table U p n ω) - rowError x a y p (table U p n ω))) atTop 0 := by
    simpa only [err,rowError,g,sub_sub_sub_cancel_right] using h.accurate sample hp small y
  have cov := sample.approximateHC hp (h.smoothError y) close
    (h.consistent sample hp small y false) pos ((h.rowDelta y) ▸ pos) hc
  have zero : rowError x a y p p = 0 := sub_self _
  simp only [limitVariance,Bool.false_eq_true,ite_false] at cov
  rw [zero,← h.rowDelta y,div_self (Real.sqrt_pos.mpr pos).ne',mul_one] at cov
  unfold Covers
  rw [← eq]
  apply cov.congr
  intro n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_Icc,fitted,err,x]
  constructor <;> intro hm <;> constructor <;> linarith [hm.1,hm.2]

end
end CausalEconometrics.Entropy
