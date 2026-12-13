import ProfileInference.EntropyDerivative

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {a p : I → ℝ} {B : (I → ℝ) → J → ℝ}

def fixedIF (x : I → J → ℝ) (a y p : I → ℝ) (i : I) :=
  regression x a y (tilt x a) p i / share a p

def mixIF (x : I → J → ℝ) (a y p : I → ℝ) (i : I) :=
  composition x a y p i / share a p

def fixedVariance (x : I → J → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * (fixedIF x a y p i)^2

def mixVariance (x : I → J → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * (mixIF x a y p i)^2

theorem Model.center (h : Model x a p) (y : I → ℝ) :
    (∑ i, p i * regression x a y (tilt x a) p i) = 0 ∧
    (∑ i, p i * composition x a y p i) = 0 := by
  constructor
  · simp only [regression,mul_sub,Finset.sum_sub_distrib,
      (h.treated.center y).self_of_nhds,((h.controls h.localFit.1 rfl).center y).self_of_nhds,sub_zero]
  · simp only [composition,← mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    change _ - share a p * effect x a y p = 0
    rw [effect,average,id_eq,mul_div_cancel₀ _ h.mass.ne']
    exact sub_self _

/-- With the averaging distribution held fixed, estimating the tilt or
keeping its coefficients fixed yields the same first derivative. -/
theorem Model.fixedRows [DecidableEq I] (h : Model x a p) (y : I → ℝ)
    (sm : ContDiffAt ℝ 1 B p) (same : B p = tilt x a p) (i : I) :
    HasDerivAt (fun t => average x a y B (fun _ => p) (line p (Pi.single i 1 - p) t))
      (fixedIF x a y p i) 0 := by
  have eq := h.averageChange y (Pi.single i 1 - p) sm same (Q := fun _ => p)
    rfl (hasDerivAt_const (0:ℝ) p)
  simpa [fixedIF,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib,(h.center y).1] using eq

theorem Model.contamination [DecidableEq I] (h : Model x a p) (y : I → ℝ) (i : I) :
    fderiv ℝ (effect x a y) p (Pi.single i 1 - p) =
      fixedIF x a y p i + mixIF x a y p i := by
  have eq := h.averageChange y (Pi.single i 1 - p) h.localFit.1 rfl (Q := id)
    rfl (lineDeriv _ _)
  rw [(direction (h.smoothEffect y) _).unique eq]
  simp [fixedIF,mixIF,Pi.single_apply,ite_mul,sub_mul,Finset.sum_sub_distrib,
    (h.center y).1,(h.center y).2,add_div]

/-- The empirical cross term vanishes by the treated least-squares
equations, even with heterogeneous fitted contrasts. -/
theorem Model.cross (h : Model x a p) (y : I → ℝ) :
    ∑ i, p i * (fixedIF x a y p i * mixIF x a y p i) = 0 := by
  let t := IPWRA.fit (divisor x 0) x a y p
  let c := IPWRA.fit (divisor x (tilt x a)) x (1-a) y p
  obtain ⟨b,hb⟩ := h.intercept
  let d := t - c - effect x a y p • b
  have shift (i) : predictor x d i = gap x a y (tilt x a) p i - effect x a y p := by
    have scale : predictor x (effect x a y p • b) i = effect x a y p := by
      have eq : predictor x b i = 1 := congrFun hb i
      simp only [predictor,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
      rw [show ∑ j, b j * x i j = 1 from eq,mul_one]
    unfold d
    rw [predictSub,predictSub,scale]
    rfl
  have zero := orthogonal (h.treated.fit.normal y).self_of_nhds d
  refine Eq.trans ?_ ((congrArg (· / (share a p)^2) zero).trans (zero_div _))
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift,weightEq,zeroWeight]
  simp only [fixedIF,mixIF,regression,composition,row,zeroWeight,m,IPWRA.prediction]
  unfold w
  rcases h.binary i with hi|hi <;> simp only [Pi.sub_apply,Pi.one_apply,hi] <;> ring

theorem Model.sumSquares (h : Model x a p) (y : I → ℝ) :
    ∑ i, p i * (fixedIF x a y p i + mixIF x a y p i)^2 =
      fixedVariance x a y p + mixVariance x a y p := by
  rw [← add_zero (fixedVariance _ _ _ _ + _),← mul_zero (2:ℝ),← h.cross y,
    fixedVariance,mixVariance,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Model.varianceEq [LinearOrder I] (h : Model x a p) (y : I → ℝ) :
    (fun q => fixedVariance x a y q + mixVariance x a y q) =ᶠ[𝓝 p]
      Bootstrap.deltaVariance (effect x a y) := by
  filter_upwards [h.near] with q hq
  rw [← hq.sumSquares y,Bootstrap.deltaVariance]
  exact Finset.sum_congr rfl fun i _ => by rw [hq.contamination]

theorem Model.smoothFixed (h : Model x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (fixedVariance x a y) p := by
  have mass : ContDiffAt ℝ 1 (share a) p := by unfold share treatedMass; fun_prop
  have f (i) : ContDiffAt ℝ 1 (fun q => row x a y 0 q i) p :=
    (contDiffAt_const (c := w x a 0 p i)).mul ((contDiffAt_const (c := y i)).sub (h.treated.smoothM y i))
  have g (i) : ContDiffAt ℝ 1 (fun q => row x (1-a) y (tilt x a) q i) p :=
    (contDiffAt_const.mul ((oddsSmooth x i).contDiffAt.comp p h.localFit.1)).mul
      (contDiffAt_const.sub ((h.controls h.localFit.1 rfl).smoothM y i))
  exact ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul
    ((((f i).sub (g i)).fun_div mass h.mass.ne').pow 2)

end
end CausalEconometrics.Entropy
