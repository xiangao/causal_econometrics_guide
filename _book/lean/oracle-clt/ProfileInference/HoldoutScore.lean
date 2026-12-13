import ProfileInference.HoldoutBias

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

/-- A fixed score and the profile effect it identifies, tested
against all measurable weights of absolute value at most one. -/
structure Evaluation (μ : Measure Z) (x : Z → X) where
  score : Z → ℝ
  effect : X → ℝ
  mx : Measurable x
  ms : Measurable score
  lp : MemLp score 2 μ
  tau : MemLp (effect ∘ x) 2 μ
  valid : ∀ b : Column X,
    (∫ z, b.x (x z)*score z ∂μ) = ∫ z, b.x (x z)*effect (x z) ∂μ

variable (T : Arm μ x d y) (C : Arm μ x (fun z => 1-d z) y) (G F : Fit μ x)

/-- General fixed fits identify the contrast of the shifted means. -/
def fitted : Evaluation μ x where
  score z := T.score G z - C.score F z
  effect u := T.target G u - C.target F u
  mx := T.mx
  ms := (T.measurable G).sub (C.measurable F)
  lp := (T.square G).sub (C.square F)
  tau := (T.targetLp G).sub (C.targetLp F)
  valid b := by
    have i := (weightedLp b (T.square G) T.mx).integrable (by norm_num)
    have j := (weightedLp b (C.square F) T.mx).integrable (by norm_num)
    have a := (weightedLp b (T.targetLp G) T.mx).integrable (by norm_num)
    have e := (weightedLp b (C.targetLp F) T.mx).integrable (by norm_num)
    simp only [mul_sub]
    erw [integral_sub i j,integral_sub a e,T.weightedMean G b,C.weightedMean F b]
    rfl

theorem identified (ht : T.Correct G) (hc : C.Correct F) (u : X) :
    (fitted T C G F).effect u = T.m u - C.m u := by
  simp only [fitted,T.exactTarget G ht,C.exactTarget F hc]

theorem binaryScore (z : Z) (q m a : ℝ) (lo : 0 < q) (hi : q < 1)
    (wg : G.w (x z) = q⁻¹) (wf : F.w (x z) = (1-q)⁻¹)
    (fg : G.f (x z) = m+(1-q)*a) (ff : F.f (x z) = m-q*a) :
    (fitted T C G F).score z = BLP.forestScore (d z) (y z) q m a := by
  rw [BLP.forestAIPW _ _ _ _ _ (T.binary z) lo hi]
  simp only [fitted,Arm.score,IRM.augmented,wg,wf,fg,ff,div_eq_mul_inv]
  ring

def observations (U : ℕ → Ω → Z) (g : Z → ℝ) (_n i : ℕ) (t : Ω) := g (U i t)

omit [MeasurableSpace Z] [IsProbabilityMeasure P] in
theorem exactRows (g : Z → ℝ) :
    smallMean P (fun i => g ∘ U i) (observations U g) ∧
    smallSquare P (fun i => g ∘ U i) (observations U g) := by
  simp [smallMean,smallSquare,observations,scoreMean,TendstoInMeasure]
  intro ε h; simp [h.ne']

end
end CausalEconometrics.Holdout
