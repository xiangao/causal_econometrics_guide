import ProfileInference.EntropyCoverage

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Entropy
open Bootstrap Regression
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {a y p : I → ℝ}

def rowTarget (a g q : I → ℝ) := (∑ i, treatedMass a q i * g i) / share a q

def rowError (x : I → J → ℝ) (a y p q : I → ℝ) :=
  effect x a y q - rowTarget a (gap x a y (tilt x a) p) q

theorem Model.smoothError (h : Model x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (rowError x a y p) p := by
  apply (h.smoothEffect y).sub
  have mass (i) : ContDiffAt ℝ 1 (fun q => treatedMass a q i) p :=
    (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const
  exact (ContDiffAt.sum fun i _ => (mass i).mul contDiffAt_const).fun_div
    (ContDiffAt.sum fun i _ => mass i) h.mass.ne'

theorem Model.targetChange (h : Model x a p) (y v : I → ℝ) :
    HasDerivAt (fun t => rowTarget a (gap x a y (tilt x a) p) (line p v t))
      ((∑ i, v i * composition x a y p i) / share a p) 0 := by
  let g := gap x a y (tilt x a) p
  have dm (i) : HasDerivAt (fun t => treatedMass a (line p v t) i) (v i * a i) 0 :=
    (hasDerivAt_pi.mp (lineDeriv p v) i).mul_const _
  have dn : HasDerivAt (fun t => ∑ i, treatedMass a (line p v t) i * g i)
      (∑ i, v i * a i * g i) 0 := HasDerivAt.fun_sum fun i _ => (dm i).mul_const _
  have dd : HasDerivAt (fun t => share a (line p v t)) (∑ i, v i * a i) 0 :=
    HasDerivAt.fun_sum fun i _ => dm i
  have div := dn.fun_div dd (by rw [atZero]; exact h.mass.ne')
  have eq : ∑ i, treatedMass a p i * g i = effect x a y p * share a p := by
    rw [effect,average,id_eq,div_mul_cancel₀ _ h.mass.ne']
  rw [atZero,eq] at div
  convert! div using 1
  simp only [composition,← mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,g]
  field_simp [h.mass.ne']

theorem Model.rowDelta [LinearOrder I] (h : Model x a p) (y : I → ℝ) :
    fixedVariance x a y p = deltaVariance (rowError x a y p) p := by
  apply Finset.sum_congr rfl
  intro i _
  let v := Pi.single i (1:ℝ) - p
  have diff := (direction (h.smoothEffect y) v).sub (h.targetChange y v)
  have eq := (direction (h.smoothError y) v).unique diff
  have value : fderiv ℝ (rowError x a y p) p (Pi.single i 1 - p) = fixedIF x a y p i := by
    simpa [v,h.contamination,mixIF,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib,
      (h.center y).2] using eq
  rw [value]

variable {Ω H : Type*} [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    [Fintype H] [DecidableEq H] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {f : I → H} {m₁ m₀ : H → ℝ}

/-- The estimand now varies with the treated covariates in the original
sample. This is repeated-sampling coverage, not conditional coverage. -/
theorem treatedRowsCoverage (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (tr : IPWRA.CellMeans f a y p m₁) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₁ ∧ IPWRA.Includes z m₀)
    (pos : 0 < fixedVariance (z ∘ f) a y p) (c : ℝ) (hc : 0 ≤ c) :
    let T := fitted U p (effect (z ∘ f) a y)
    let se := hcZero U p (fixedVariance (z ∘ f) a y)
    let θ := fitted U p (rowTarget a (fun i => m₁ (f i) - m₀ (f i)))
    Tendsto (fun n => P {ω | θ n ω ∈ Set.Icc (T n ω - c * se n ω) (T n ω + c * se n ω)})
      atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-c) c))) := by
  intro T se θ
  have yes := tr.predict h.treated.fit (s := fun u => (odds z 0 u)⁻¹)
    (fun _ => rfl) correct.1
  have no := co.predict (h.controls h.localFit.1 rfl).fit
    (s := fun u => (odds z (tilt (z ∘ f) a p) u)⁻¹) (fun _ => rfl) correct.2
  have eq : gap (z ∘ f) a y (tilt (z ∘ f) a) p = fun i => m₁ (f i) - m₀ (f i) := by
    funext i
    exact congrArg₂ (· - ·) (yes i) (no i)
  have cov := (sample.hcWald hp (h.smoothError y) (h.smoothFixed y).continuousAt
    (h.rowDelta y) pos c hc).2.2
  have zero : rowError (z ∘ f) a y p p = 0 := sub_self _
  have err (n ω) : fitted U p (rowError (z ∘ f) a y p) n ω = T n ω - θ n ω := by
    rw [fitted,rowError,eq]
    rfl
  rw [zero] at cov
  apply cov.congr
  intro n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_Icc,err]
  unfold se
  constructor <;> intro hmem <;> constructor <;> linarith [hmem.1,hmem.2]

end
end CausalEconometrics.Entropy
