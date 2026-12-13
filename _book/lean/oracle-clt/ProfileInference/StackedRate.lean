import ProfileInference.StackedJacobian

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Stacked
open Bootstrap
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ} {w : Bool}

theorem Regular.bound (h : Regular w z x a p) (y : I → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (p,(0 : Coefs J K)), ∀ c,
      residual w z x a y v.1 c = v.2 →
      ‖estimate w z x a y v.1 c - exactEffect w z x a y v.1‖ ≤ C * ‖v.2‖ := by
  obtain ⟨sm,_,eq⟩ := h.properties y
  obtain ⟨C,s,hs,lip⟩ := sm.exists_lipschitzOnWith
  have fst : Tendsto Prod.fst (𝓝 (p,(0 : Coefs J K))) (𝓝 p) := continuous_fst.continuousAt
  have zero := fst.prodMk_nhds (tendsto_const_nhds (x := (0 : Coefs J K)))
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hs,eq,zero.eventually hs] with v hv same hv0
  intro c hc
  have he : estimate w z x a y v.1 c = surface w z x a y v := by
    rw [valueRecover,same.2 c hc]
  rw [he,← surfaceZero]
  simpa [Prod.norm_def] using lip.norm_sub_le hv hv0

theorem Regular.smooth (h : Regular w z x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (exactEffect w z x a y) p := by
  have g : ContDiffAt ℝ 1 (fun q : I → ℝ => (q,(0 : Coefs J K))) p := by fun_prop
  have sm := (h.properties y).1
  have comp := sm.comp (f := fun q : I → ℝ => (q,(0 : Coefs J K))) p g
  simpa only [Function.comp_def,surfaceZero] using comp

variable [LinearOrder I]

/-- Vary frequencies in the direction of one record, holding all equation
residuals fixed. This takes the derivative of the equations, not the solver. -/
def sandwich (G : Input I J K → ℝ) (v : Input I J K) :=
  ∑ i, v.1 i * (fderiv ℝ G v (Pi.single i 1 - v.1,0))^2

theorem sandwichContinuous {G : Input I J K → ℝ} (sm : ContDiffAt ℝ 1 G (p,0)) :
    ContinuousAt (sandwich G) (p,0) := by
  have dd := sm.continuousAt_fderiv one_ne_zero
  unfold sandwich
  apply tendsto_finsetSum
  intro i _
  have dir : ContinuousAt (fun v : Input I J K => (Pi.single i 1 - v.1,(0 : Coefs J K))) (p,0) :=
    (continuousAt_const.sub continuousAt_fst).prodMk_nhds continuousAt_const
  exact (((continuous_apply i).comp continuous_fst).continuousAt.mul ((dd.clm_apply dir).pow 2)).tendsto

theorem Regular.variance (h : Regular w z x a p) (y : I → ℝ) :
    sandwich (surface w z x a y) (p,0) = deltaVariance (exactEffect w z x a y) p := by
  have g : HasFDerivAt (fun q : I → ℝ => (q,(0 : Coefs J K)))
      (ContinuousLinearMap.inl ℝ (I → ℝ) (Coefs J K)) p :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have df := ((h.properties y).1.differentiableAt one_ne_zero).hasFDerivAt
  have eq := df.comp (f := fun q : I → ℝ => (q,(0 : Coefs J K))) p g
  simp only [Function.comp_def,surfaceZero] at eq
  unfold deltaVariance
  rw [eq.fderiv]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}

abbrev Solver (I J K : Type*) := ℕ → (I → ℝ) → Coefs J K

def errorSize (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (r : Solver I J K) (n : ℕ) (q : I → ℝ) := ‖residual w z x a y q (r n q)‖

def result (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (r : Solver I J K) (n : ℕ) (q : I → ℝ) := estimate w z x a y q (r n q)

def varianceAt (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (r : Solver I J K) (n : ℕ) (q : I → ℝ) :=
  ∑ i, q i * (linearization w z x a y (q,r n q) (Pi.single i 1 - q,0))^2

variable {r : Solver I J K}

theorem diverges : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem Regular.close (h : Regular w z x a p)
    (sample : UniformSeeds P U) (hp : Weights p)
    (small : Negligible P U p (errorSize w z x a y r)) :
    Negligible P U p (fun n q => result w z x a y r n q - exactEffect w z x a y q) := by
  obtain ⟨C,_,bound⟩ := h.bound y
  apply small.transfer sample hp
  intro k q inc lim tol
  have err := ProfileInference.unscale (diverges.comp inc.tendsto_atTop) tol
  have res : Tendsto (fun i => residual w z x a y (q i) (r (k i) (q i))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr err
  have ub := tol.const_mul C
  rw [mul_zero] at ub
  apply squeeze_zero_norm' _ ub
  filter_upwards [(lim.prodMk_nhds res).eventually bound] with i hi
  have nn : 0 ≤ root (k i) := Real.sqrt_nonneg _
  rw [norm_mul,Real.norm_of_nonneg nn,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hi (r (k i) (q i)) rfl) nn

theorem Regular.consistent (h : Regular w z x a p)
    (sample : UniformSeeds P U) (hp : Weights p)
    (small : Negligible P U p (errorSize w z x a y r)) :
    TendstoInMeasure P (fun n ω => varianceAt w z x a y r n (table U p n ω)) atTop
      (fun _ => deltaVariance (exactEffect w z x a y) p) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (tableStatistic (sample.tableMeas p n) (tableRational U p n)
      (varianceAt w z x a y r n)).aestronglyMeasurable)).mpr
  intro k inc
  have err := small (fun _ => p) (Eventually.of_forall fun _ => hp) tendsto_const_nhds
  obtain ⟨l,hl,sub⟩ := (err.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [sample.law hp,sub] with ω path diff
  let t := fun i => table U p (k (l i)) ω
  have lim : Tendsto t atTop (𝓝 p) := path.comp (inc.comp hl).tendsto_atTop
  have res : Tendsto (fun i => residual w z x a y (t i) (r (k (l i)) (t i))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (ProfileInference.unscale (diverges.comp (inc.comp hl).tendsto_atTop) diff)
  rw [← h.variance y]
  have pair := lim.prodMk_nhds res
  apply ((sandwichContinuous (h.properties y).1).tendsto.comp pair).congr'
  filter_upwards [pair.eventually (h.jacobian y)] with i hi
  have eq := (hi (t i,r (k (l i)) (t i)) rfl).2
  change sandwich (surface w z x a y) (t i,residual w z x a y (t i) (r (k (l i)) (t i))) =
    varianceAt w z x a y r (k (l i)) (t i)
  unfold sandwich varianceAt
  rw [eq]

end
end CausalEconometrics.Stacked
