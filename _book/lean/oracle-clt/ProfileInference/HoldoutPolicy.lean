import ProfileInference.HoldoutScore

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

/-- A binary profile rule. For a policy we code treatment as one.
For a subgroup we code membership as one. -/
structure Rule (X : Type*) [MeasurableSpace X] where
  take : X → ℝ
  meas : Measurable take
  binary : ∀ u, take u = 0 ∨ take u = 1

variable (A B : Rule X) (E : Evaluation μ x) (c : ℝ)

def everyone (X : Type*) [MeasurableSpace X] : Rule X :=
  ⟨fun _ => 1,measurable_const,fun _ => Or.inr rfl⟩

def Rule.column : Column X :=
  ⟨A.take,A.meas,fun u => by rcases A.binary u with h|h <;> simp [h]⟩

def difference : Column X where
  x u := A.take u-B.take u
  mx := A.meas.sub B.meas
  unit u := by
    rcases A.binary u with a|a <;> rcases B.binary u with b|b <;> norm_num [a,b]

def reward (choice treated control cost : ℝ) :=
  choice*(treated-cost)+(1-choice)*control

theorem pairedReward (a b t k c : ℝ) :
    reward a t k c - reward b t k c = (a-b)*(t-k-c) := by unfold reward; ring

def gain (z : Z) := (A.take (x z)-B.take (x z))*(E.score z-c)

def value := ∫ z, (A.take (x z)-B.take (x z))*(E.effect (x z)-c) ∂μ

omit [IsProbabilityMeasure μ] in
theorem gainMeas : Measurable (gain A B E c) :=
  ((A.meas.comp E.mx).sub (B.meas.comp E.mx)).mul (E.ms.sub measurable_const)

theorem gainLp : MemLp (gain A B E c) 2 μ :=
  weightedLp (difference A B) (E.lp.sub (memLp_const c)) E.mx

theorem gainMean : (∫ z, gain A B E c z ∂μ) = value A B E c := by
  let b := difference A B
  have i := (weightedLp b E.lp E.mx).integrable (by norm_num)
  have j := (weightedLp b E.tau E.mx).integrable (by norm_num)
  have k := (weightedLp b (memLp_const (μ := μ) c) E.mx).integrable (by norm_num)
  change (∫ z, b.x (x z)*(E.score z-c) ∂μ) = ∫ z, b.x (x z)*(E.effect (x z)-c) ∂μ
  simp only [mul_sub]
  erw [integral_sub i k,integral_sub j k,E.valid b]
  rfl

def mean (U : ℕ → Ω → Z) (g : Z → ℝ) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => g (U i t))

def se (U : ℕ → Ω → Z) (g : Z → ℝ) (n : ℕ) (t : Ω) :=
  scoreSE n (fun i => g (U i t))

omit [IsProbabilityMeasure μ] in
theorem meanWald (s : Sample P μ U) (g : Z → ℝ) (mg : Measurable g) (lp : MemLp g 2 μ)
    (pos : 0 < Var[g; μ]) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (mean U g) (se U g) (∫ v, g v ∂μ) (Real.sqrt (Var[g; μ])) z := by
  have law := ((s.law 0).identDistrib HasLaw.id).comp mg
  obtain ⟨r,m⟩ := exactRows (P := P) (U := U) g
  exact fittedRowInference P (fun i => g ∘ U i) (law.memLp_iff.mpr lp)
    (s.ind.comp (fun _ => g) (fun _ => mg))
    (fun i => ((s.law i).identDistrib (s.law 0)).comp mg) _ z hz law.integral_eq
    ⟨_,Real.sqrt_nonneg _⟩ (Real.sqrt_pos.mpr pos)
    (law.variance_eq.trans (Real.sq_sqrt pos.le).symm) (observations U g)
    (fun _ i => (mg.comp (s.meas i)).aemeasurable) m r

/-- Inference on two fixed policies evaluated on the same subjects.
Set B to everyone for the book's gain over treating all subjects. -/
theorem policyInterval (s : Sample P μ U) (pos : 0 < Var[gain A B E c; μ])
    (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (mean U (gain A B E c)) (se U (gain A B E c))
      (value A B E c) (Real.sqrt (Var[gain A B E c; μ])) z := by
  rw [← gainMean]
  exact meanWald s _ (gainMeas A B E c) (gainLp A B E c) pos z hz

end
end CausalEconometrics.Holdout
