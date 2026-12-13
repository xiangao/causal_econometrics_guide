import ProfileInference.EntropyJointRate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Bootstrap
noncomputable section

variable {I J H Ω : Type*} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {x : I → J → ℝ} {a y p : I → ℝ} {r : Rule I J}
    {f : I → H} {m₀ m₁ : H → ℝ} {D : (J → ℝ) → I → J → ℝ}

/-- Fixed population target. The variance is the actual population
value of the chosen sandwich, including its difference step. -/
theorem population (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀ ∨ LogOdds f z a p)
    (small : Precision P U (z ∘ f) a y p r) (jac : Regular (z ∘ f) a p D)
    (full : Bool) (pos : 0 < fullVariance (z ∘ f) a y p)
    (wp : 0 < working full (z ∘ f) a y p D) {c : ℝ} (hc : 0 ≤ c) :
    let V := fullVariance (z ∘ f) a y p
    let W := working full (z ∘ f) a y p D
    Covers P U p (result (z ∘ f) a r) (varianceAt full (z ∘ f) a y r D)
      (fun _ _ => target f a y m₀ p) c (c * (Real.sqrt W / Real.sqrt V)) := by
  have eq : fullVariance (z ∘ f) a y p = deltaVariance (effect (z ∘ f) a y) p :=
    (h.varianceEq y).eq_of_nhds
  have cov := sample.approximateHC hp (h.smoothEffect y) (accurate h sample hp small)
    (consistent h sample hp small jac full) wp (eq ▸ pos) hc
  rw [← eq,h.identify means correct] at cov
  exact cov

/-- The moving target depends on the treated covariates in each sample. -/
theorem treatedRows (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (tr : IPWRA.CellMeans f a y p m₁) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₁ ∧ IPWRA.Includes z m₀)
    (small : Precision P U (z ∘ f) a y p r) (jac : Regular (z ∘ f) a p D)
    (pos : 0 < fixedVariance (z ∘ f) a y p)
    (wp : 0 < working false (z ∘ f) a y p D) {c : ℝ} (hc : 0 ≤ c) :
    Covers P U p (result (z ∘ f) a r) (varianceAt false (z ∘ f) a y r D)
      (fitted U p (rowTarget a (fun i => m₁ (f i) - m₀ (f i)))) c
      (c * (Real.sqrt (working false (z ∘ f) a y p D) / Real.sqrt (fixedVariance (z ∘ f) a y p))) := by
  let x := z ∘ f
  let g := gap x a y (tilt x a) p
  let err := fun n q => result x a r n q - rowTarget a g q
  have yes := tr.predict h.treated.fit (s := fun u => (odds z 0 u)⁻¹)
    (fun _ => rfl) correct.1
  have no := co.predict (h.controls h.localFit.1 rfl).fit
    (s := fun u => (odds z (tilt x a p) u)⁻¹) (fun _ => rfl) correct.2
  have eq : g = fun i => m₁ (f i) - m₀ (f i) := by
    funext i
    exact congrArg₂ (· - ·) (yes i) (no i)
  have close : TendstoInMeasure P (fun n ω => root n *
      (err n (table U p n ω) - rowError x a y p (table U p n ω))) atTop 0 := by
    simpa only [err,rowError,g,sub_sub_sub_cancel_right] using accurate h sample hp small
  have cov := sample.approximateHC hp (h.smoothError y) close
    (consistent h sample hp small jac false) wp ((h.rowDelta y) ▸ pos) hc
  have zero : rowError x a y p p = 0 := sub_self _
  rw [zero,← h.rowDelta y] at cov
  unfold Covers
  rw [← eq]
  apply cov.congr
  intro n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_Icc,fitted,err,x]
  constructor <;> intro hm <;> constructor <;> linarith [hm.1,hm.2]

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem analyticLimit (h : Model x a p) (y : I → ℝ) (full : Bool) :
    working full x a y p (fun _ => x) = limitVariance full x a y p :=
  exactSandwich h y full

theorem analyticPopulation (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀ ∨ LogOdds f z a p)
    (small : Precision P U (z ∘ f) a y p r)
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    let V := fullVariance (z ∘ f) a y p
    let W := fixedVariance (z ∘ f) a y p
    let covered := fun full => Covers P U p (result (z ∘ f) a r)
      (varianceAt full (z ∘ f) a y r (fun _ => z ∘ f)) (fun _ _ => target f a y m₀ p) c
    covered true c ∧ covered false (c * (Real.sqrt W / Real.sqrt V)) := by
  intro V W covered
  have vp : 0 < V := add_pos_of_pos_of_nonneg pos (Finset.sum_nonneg
    (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _)))
  have law := population sample hp z h means correct small (analytic h)
  have full := law true vp (by rw [analyticLimit h]; exact vp) hc
  have fixed := law false vp (by rw [analyticLimit h]; exact pos) hc
  simp only [analyticLimit h,limitVariance,ite_true,Bool.false_eq_true,ite_false] at full fixed
  rw [div_self (Real.sqrt_pos.mpr vp).ne',mul_one] at full
  exact ⟨full,fixed⟩

theorem analyticRows (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (tr : IPWRA.CellMeans f a y p m₁) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₁ ∧ IPWRA.Includes z m₀)
    (small : Precision P U (z ∘ f) a y p r)
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    Covers P U p (result (z ∘ f) a r) (varianceAt false (z ∘ f) a y r (fun _ => z ∘ f))
      (fitted U p (rowTarget a (fun i => m₁ (f i) - m₀ (f i)))) c c := by
  have cov := treatedRows sample hp z h tr co correct small (analytic h) pos
    (by rw [analyticLimit h]; exact pos) hc
  simp only [analyticLimit h,limitVariance,Bool.false_eq_true,ite_false,
    div_self (Real.sqrt_pos.mpr pos).ne',mul_one] at cov
  exact cov

end
end CausalEconometrics.Entropy.Joint
