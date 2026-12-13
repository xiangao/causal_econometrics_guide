import ProfileInference.EntropyQuadratic

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Entropy
open Bootstrap Regression
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p y : I → ℝ}

abbrev Solver (I J : Type*) := ℕ → (I → ℝ) → J → ℝ

def imbalance (x : I → J → ℝ) (a : I → ℝ) (r : Solver I J) (n : ℕ) (q : I → ℝ) :=
  moments x a (q,r n q)

def estimate (x : I → J → ℝ) (a y : I → ℝ) (r : Solver I J) (n : ℕ) (q : I → ℝ) :=
  atTilt x a y q (r n q)

/-- Plug the reported tilt into the residual and composition formulas.
The two arm regressions solve their weighted normal equations exactly. -/
def plug (full : Bool) (x : I → J → ℝ) (a y q : I → ℝ) (b : J → ℝ) :=
  let B := fun _ : I → ℝ => b
  (∑ i, q i * (regression x a y B q i / share a q)^2) +
    if full then ∑ i, q i * (a i * (gap x a y B q i - atTilt x a y q b) / share a q)^2 else 0

def variance (full : Bool) (x : I → J → ℝ) (a y : I → ℝ) (r : Solver I J)
    (n : ℕ) (q : I → ℝ) := plug full x a y q (r n q)

def limitVariance (full : Bool) (x : I → J → ℝ) (a y p : I → ℝ) :=
  if full then fullVariance x a y p else fixedVariance x a y p

theorem plugZero (full : Bool) (x : I → J → ℝ) (a y p : I → ℝ) :
    plug full x a y p (shiftedTilt x a (p,0)) = limitVariance full x a y p := by
  cases full <;> simp only [plug,limitVariance,fullVariance,fixedVariance,fixedIF,
    mixVariance,mixIF,composition,effect,atTilt,average,regression,gap,row,w,m,
    IPWRA.prediction,IPWRA.fit,controlWeight,tiltZero,ite_true,Bool.false_eq_true,ite_false,add_zero]

theorem Model.plugContinuous (h : Model x a p) (y : I → ℝ) (full : Bool) :
    ContinuousAt (fun v : Offset I J => plug full x a y v.1 (shiftedTilt x a v)) (p,0) := by
  let B := fun v : Offset I J => fun _ : I → ℝ => shiftedTilt x a v
  have q (i) : ContinuousAt (fun v : Offset I J => v.1 i) (p,0) := by fun_prop
  have den : ContinuousAt (fun v : Offset I J => share a v.1) (p,0) := by
    unfold share treatedMass
    fun_prop
  have tr (i) : ContinuousAt (fun v : Offset I J => row x a y 0 v.1 i) (p,0) := by
    simp only [row,zeroWeight]
    exact continuousAt_const.mul (continuousAt_const.sub (h.predictions y i).1.continuousAt)
  have co (i) : ContinuousAt (fun v => row x (1-a) y (B v) v.1 i) (p,0) :=
    (continuousAt_const.mul ((oddsSmooth x i).continuous.continuousAt.comp h.perturb.1.continuousAt)).mul
      (continuousAt_const.sub (h.predictions y i).2.continuousAt)
  apply ContinuousAt.add
  · apply tendsto_finsetSum
    intro i _
    exact (q i).mul
      ((((tr i).sub (co i)).div den h.mass.ne').pow 2)
  cases full
  · exact continuousAt_const
  apply tendsto_finsetSum
  intro i _
  exact (q i).mul
    (((continuousAt_const.mul (((h.predictions y i).1.continuousAt.sub
      (h.predictions y i).2.continuousAt).sub (h.smoothAdjusted y).continuousAt)).div den h.mass.ne').pow 2)

variable {Ω : Type*} [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {r : Solver I J}

/-- For the adjusted estimate the required rate is on squared imbalance. -/
def Precision (P : Measure Ω) (U : ℕ → Ω → ℝ) (x : I → J → ℝ) (a p : I → ℝ)
    (r : Solver I J) :=
  TendstoInMeasure P (fun n ω => root n * ‖imbalance x a r n (table U p n ω)‖^2) atTop 0

theorem Precision.transfer {A : ℕ → (I → ℝ) → ℝ} {t : ℝ}
    (small : Precision P U x a p r) (sample : UniformSeeds P U) (hp : Weights p)
    (rule : ∀ (k : ℕ → ℕ) (q : ℕ → I → ℝ), StrictMono k → Tendsto q atTop (𝓝 p) →
      Tendsto (fun i => root (k i) * ‖imbalance x a r (k i) (q i)‖^2) atTop (𝓝 0) →
      Tendsto (fun i => imbalance x a r (k i) (q i)) atTop (𝓝 0) →
      Tendsto (fun i => A (k i) (q i)) atTop (𝓝 t)) :
    TendstoInMeasure P (fun n ω => A n (table U p n ω)) atTop (fun _ => t) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (tableStatistic (sample.tableMeas p n) (tableRational U p n) (A n)).aestronglyMeasurable)).mpr
  intro k inc
  obtain ⟨l,hl,sub⟩ := (TendstoInMeasure.comp small inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [sample.law hp,sub] with ω path diff
  let q := fun i => table U p (k (l i)) ω
  have top := (inc.comp hl).tendsto_atTop
  apply rule (k ∘ l) q (inc.comp hl) (path.comp top) diff
  have div : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have sq : Tendsto (fun i => ‖imbalance x a r (k (l i)) (q i)‖^2) atTop (𝓝 0) :=
    ProfileInference.unscale (div.comp top) diff
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _),q,Function.comp_def] using sq.sqrt

theorem Model.accurate (h : Model x a p) (sample : UniformSeeds P U) (hp : Weights p)
    (small : Precision P U x a p r) (y : I → ℝ) :
    TendstoInMeasure P (fun n ω => root n *
      (estimate x a y r n (table U p n ω) - effect x a y (table U p n ω))) atTop 0 := by
  obtain ⟨C,_,bound⟩ := h.balanceBound y
  apply small.transfer (A := fun n q => root n * (estimate x a y r n q - effect x a y q))
    (t := 0) sample hp
  intro k q _ lim tol res
  have ub := tol.const_mul C
  rw [mul_zero] at ub
  apply squeeze_zero_norm' _ ub
  filter_upwards [(lim.prodMk_nhds res).eventually bound] with i hi
  have nn : 0 ≤ root (k i) := Real.sqrt_nonneg _
  rw [norm_mul,Real.norm_of_nonneg nn,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hi (r (k i) (q i)) rfl) nn

theorem Model.consistent (h : Model x a p) (sample : UniformSeeds P U) (hp : Weights p)
    (small : Precision P U x a p r) (y : I → ℝ) (full : Bool) :
    TendstoInMeasure P (fun n ω => variance full x a y r n (table U p n ω)) atTop
      (fun _ => limitVariance full x a y p) := by
  apply small.transfer (A := variance full x a y r) sample hp
  intro k q _ lim _ res
  rw [← plugZero]
  have pair := lim.prodMk_nhds res
  apply ((h.plugContinuous y full).tendsto.comp pair).congr'
  filter_upwards [pair.eventually h.perturb.2] with i hi
  exact congrArg (plug full x a y (q i)) (hi (r (k i) (q i)) rfl)

end
end CausalEconometrics.Entropy
