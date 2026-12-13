import ProfileInference.ScoreSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Vec I} {b : ℕ → Ω → Vec J}
open EventQML

def estimate (X : ℕ → Ω → Vec I) (F : Score I J) (c : Vec J → ℝ)
    (b : ℕ → Ω → Vec J) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ range n, (influence F c (b n ω) (avg X n ω) (X i ω))^2) / n

def weights [DecidableEq I] (A : Vec I →L[ℝ] ℝ) (i : I) := A (Pi.single i 1)

theorem applyWeights [DecidableEq I] (A : Vec I →L[ℝ] ℝ) (x : Vec I) :
    linear (weights A) x = A x := by
  have e : (∑ i, x i • (Pi.single i 1 : Vec I)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e,map_sum]
  simp [linear,weights,mul_comm]

theorem Regular.sandwich [DecidableEq J] (h : Regular F c θ μ) (s : Sample P X μ) :
    variance P X F c θ μ = cross (population P (fun ω => F θ (X 0 ω)))
      (weights (sensitivity F c θ μ)) (weights (sensitivity F c θ μ)) := by
  rw [crossMoment (memLp_pi_iff.mp (s.moment.continuousLinearMap_comp (F θ))),
    variance,variance_eq_sub (s.moment.continuousLinearMap_comp _),s.center h.centerIF]
  simp [applyWeights,influence,sq]

theorem Regular.varianceLimit (h : Regular F c θ μ) (s : Sample P X μ) (f : Fit P X F θ b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => estimate X F c b n ω) atTop (𝓝 (variance P X F c θ μ)) := by
  classical
  have hm := memLp_pi_iff.mp s.moment
  let A := influence F c θ μ
  have e : variance P X F c θ μ = cross (population P (X 0)) (weights A) (weights A) := by
    rw [crossMoment hm,variance,variance_eq_sub (s.moment.continuousLinearMap_comp _),
      s.center h.centerIF]
    simp [applyWeights,A,sq]
  rw [e]
  filter_upwards [sampleLimit hm s.ind s.law,f.consistent,s.limit] with ω hg hb hx
  have hw : Tendsto (fun n => weights (influence F c (b n ω) (avg X n ω)))
      atTop (𝓝 (weights A)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have w := (h.stable.clm_apply (continuousAt_const (y := (Pi.single i (1 : ℝ))))).tendsto.comp (hb.prodMk_nhds hx)
    simpa only [Function.comp_def,weights,A] using! w
  have cont : Continuous (fun z : Gram I × Vec I => cross z.1 z.2 z.2) := by
    unfold cross
    fun_prop
  apply (cont.continuousAt.tendsto.comp (hg.prodMk_nhds hw)).congr'
  filter_upwards with n
  simp only [Function.comp_apply,sampleCross,applyWeights,estimate]

end
end CausalEconometrics.QMLInference
