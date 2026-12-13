import ProfileInference.QMLConsistency

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

abbrev Vec (I : Type) := I → ℝ
abbrev Score (I J : Type) [Fintype I] [Fintype J] := Vec J → Vec I →L[ℝ] Vec J
variable {I J : Type} [Fintype I] [Fintype J]

/-- F b maps a vector of sample moments to the gradient of the average
negative log likelihood. The same map acts on an individual record. -/
def system (F : Score I J) (x : Vec J × Vec I) := F x.1 x.2

def bread (F : Score I J) (b : Vec J) (m : Vec I) :=
  (fderiv ℝ (system F) (b,m)).comp (ContinuousLinearMap.inl ℝ (Vec J) (Vec I))

def sensitivity (F : Score I J) (c : Vec J → ℝ) (b : Vec J) (m : Vec I) :=
  (fderiv ℝ c b).comp (bread F b m).inverse

def influence (F : Score I J) (c : Vec J → ℝ) (b : Vec J) (m : Vec I) :=
  -(sensitivity F c b m).comp (F b)

structure Regular (F : Score I J) (c : Vec J → ℝ) (θ : Vec J) (μ : Vec I) : Prop where
  smooth : ContDiff ℝ 1 F
  target : ContDiff ℝ 1 c
  center : F θ μ = 0
  rank : (bread F θ μ).IsInvertible

variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}

theorem systemSmooth (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (system F) :=
  (hf.comp contDiff_fst).clm_apply contDiff_snd

theorem breadDerivative (hf : ContDiff ℝ 1 F) (b : Vec J) (m : Vec I) :
    HasFDerivAt (fun b => F b m) (bread F b m) b := by
  have h : HasFDerivAt (fun x => (x,m)) (ContinuousLinearMap.inl ℝ (Vec J) (Vec I)) b :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact ((systemSmooth hf).differentiable one_ne_zero (b,m)).hasFDerivAt.comp b h

theorem breadContinuous (hf : ContDiff ℝ 1 F) :
    Continuous (fun x : Vec J × Vec I => bread F x.1 x.2) :=
  ((systemSmooth hf).continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem Regular.stable (h : Regular F c θ μ) :
    ContinuousAt (fun x : Vec J × Vec I => influence F c x.1 x.2) (θ,μ) := by
  have hv : ContinuousAt (fun x : Vec J × Vec I => (bread F x.1 x.2).inverse) (θ,μ) :=
    (h.rank.contDiffAt_map_inverse (n := 1)).continuousAt.comp (f := fun x : Vec J × Vec I => bread F x.1 x.2) (x := (θ,μ))
      (breadContinuous h.smooth).continuousAt
  have hc : Continuous (fun x : Vec J × Vec I => fderiv ℝ c x.1) :=
    (h.target.continuous_fderiv one_ne_zero).comp continuous_fst
  exact ((hc.continuousAt.clm_comp hv).clm_comp
    (h.smooth.continuous.comp continuous_fst).continuousAt).neg

end
end CausalEconometrics.QMLInference
