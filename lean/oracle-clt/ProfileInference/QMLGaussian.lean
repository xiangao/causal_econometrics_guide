import ProfileInference.QMLMoments

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {P : Measure Ω} {Y : Ω → I → ℝ} {L : Ω → ℝ}

def gain (a : I → ℝ) : (I → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i

theorem gainApply (a y : I → ℝ) : gain a y = linear a y := by
  simp [gain,linear]

theorem linearL2 (hy : ∀ i, MemLp (fun ω => Y ω i) 2 P) (a : I → ℝ) :
    MemLp (fun ω => linear a (Y ω)) 2 P :=
  memLp_finsetSum _ fun i _ => (hy i).const_mul _

theorem gaussianError (h : HasGaussianLaw (fun ω => (L ω,Y ω)) P) (a : I → ℝ) :
    HasGaussianLaw (fun ω => ((fun _ : Unit => L ω - linear a (Y ω)),Y ω)) P := by
  let l := ContinuousLinearMap.fst ℝ ℝ (I → ℝ)
  let y := ContinuousLinearMap.snd ℝ ℝ (I → ℝ)
  let e : ℝ × (I → ℝ) →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi (fun _ => l - (gain a).comp y)
  simpa [e,l,y,gainApply] using h.map_fun (e.prod y)

def NormalEquation (P : Measure Ω) (L : Ω → ℝ) (Y : Ω → I → ℝ) (a : I → ℝ) :=
  ∀ j, cov[L,fun ω => Y ω j; P] =
    ∑ i, a i * cov[fun ω => Y ω i,fun ω => Y ω j; P]

theorem errorOrthogonal [IsProbabilityMeasure P] (hl : MemLp L 2 P)
    (hy : ∀ i, MemLp (fun ω => Y ω i) 2 P) {a : I → ℝ}
    (ha : NormalEquation P L Y a) (j : I) :
    cov[fun ω => L ω - linear a (Y ω),fun ω => Y ω j; P] = 0 := by
  rw [show (fun ω => L ω - linear a (Y ω)) = L - (fun ω => linear a (Y ω)) from rfl,
      covariance_sub_left hl (linearL2 hy a) (hy j),ha j]
  unfold linear
  rw [covariance_fun_sum_left (fun i => (hy i).const_mul (a i)) (hy j)]
  simp only [covariance_const_mul_left,sub_self]

theorem independentError (h : HasGaussianLaw (fun ω => (L ω,Y ω)) P)
    {a : I → ℝ} (ha : NormalEquation P L Y a) :
    IndepFun (fun ω => L ω - linear a (Y ω)) Y P := by
  have := h.isProbabilityMeasure
  have hl : MemLp L 2 P := h.fst.memLp (by simp)
  have hy : ∀ i, MemLp (fun ω => Y ω i) 2 P :=
    fun i => (h.snd.map_fun (ContinuousLinearMap.proj i)).memLp (by simp)
  have hi := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun _ : Unit => fun ω => L ω - linear a (Y ω))
    (Y := fun j ω => Y ω j) (gaussianError h a) (fun _ => errorOrthogonal hl hy ha)
  exact hi.comp (measurable_pi_apply ()) measurable_id

end
end CausalEconometrics.EventQML
