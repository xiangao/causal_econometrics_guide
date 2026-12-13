import ProfileInference.ScoreProducts

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

open EventQML
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Vec I} {D : Design (Vec J) I T}

def entry (i j : I) : Vec (I × I) →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)

def cost (D : Design (Vec J) I T) (b : Vec J) : Vec (I × I) →L[ℝ] ℝ :=
  ∑ t, ((Real.log (D.variance b t)) • entry (D.flag t) (D.flag t) +
    ∑ i, ∑ j, (D.row b t i * D.row b t j / D.variance b t) • entry i j)

omit [Fintype J] in
theorem costLoss (D : Design (Vec J) I T) (b : Vec J) (G : Vec (I × I)) :
    cost D b G = D.loss b (Function.curry G) := by
  simp only [cost,_root_.sum_apply,_root_.add_apply,
    _root_.smul_apply,entry,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Design.loss,score,cross,Function.curry_apply,Finset.sum_div]
  apply sum_congr rfl
  intro t _
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [MeasurableSpace Ω] [Fintype J] in
theorem sampleLoss (D : Design (Vec J) I T) (U : ℕ → Ω → Vec I) (ω : Ω)
    (n : ℕ) (b : Vec J) :
    cost D b (avg (products U) n ω) = D.average U ω n b := by
  rw [costLoss,empiricalProducts,Design.objective]

structure Smooth (D : Design (Vec J) I T) : Prop where
  row : ∀ t i, ContDiff ℝ 2 (fun b => D.row b t i)
  scale : ∀ t, ContDiff ℝ 2 (fun b => D.variance b t)

theorem Smooth.cost (h : Smooth D) : ContDiff ℝ 2 (cost D) := by
  have hn (t) (b) : D.variance b t ≠ 0 := (D.pos b t).ne'
  have r := h.row
  have v := h.scale
  unfold QMLInference.cost
  fun_prop (disch := exact hn _)

end
end CausalEconometrics.QMLInference
