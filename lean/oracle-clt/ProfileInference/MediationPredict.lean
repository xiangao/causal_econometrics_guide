import ProfileInference.MediationWorking

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
  {Ξ I J K : Type} [MeasurableSpace Ξ] [Fintype I] [Fintype J] [Fintype K]
  {μ : Measure Ξ} {U : ℕ → Ξ → Ω}
open Cox Metric ATT
namespace Logistic

def predict (X : Ω → J → ℝ) (c : J → ℝ) (x : Ω) := sigmoid (lin (X x) c)

def inverse (X : Ω → J → ℝ) (c : J → ℝ) (x : Ω) := 1+exp (-lin (X x) c)

def envelope (X : Ω → J → ℝ) (c : J → ℝ) (x : Ω) :=
  1+exp (-lin (X x) c + size (X x))

def ipw (X : Ω → J → ℝ) (Z : Ω → K → ℝ) (c : (J → ℝ) × (K → ℝ)) :=
  inverse X c.1 * inverse Z c.2

omit m
theorem prediction {X : Ω → J → ℝ} (h : ∀ j, Measurable[G] (fun x => X x j)) :
    Predict G (predict X) := by
  refine ⟨fun c => continuous_sigmoid.measurable.comp
    (Finset.measurable_sum _ fun j _ => (h j).mul_const (c j)),?_,
    fun _ _ => sigmoid_nonneg _,fun _ _ => sigmoid_le_one _⟩
  intro x
  unfold predict lin
  fun_prop

theorem dominates (X : Ω → J → ℝ) {a c : J → ℝ} (p : dist c a ≤ 1) (x : Ω) :
    inverse X c x ≤ envelope X a x := by
  have q := (lip (X x) a c).trans
    (mul_le_of_le_one_right (by unfold size;positivity) p)
  unfold inverse envelope
  gcongr
  linarith [(abs_le.mp q).1]

theorem weights {X : Ω → J → ℝ} {Z : Ω → K → ℝ}
    (h : ∀ j, Measurable[G] (fun x => X x j)) (k : ∀ j, Measurable[G] (fun x => Z x j))
    (a : J → ℝ) (b : K → ℝ) : Weight G (ipw X Z) (a,b) (envelope X a * envelope Z b) := by
  constructor
  · intro c
    have l := Finset.measurable_sum univ fun j _ => (h j).mul_const (c.1 j)
    have r := Finset.measurable_sum univ fun j _ => (k j).mul_const (c.2 j)
    exact (l.neg.exp.const_add 1).mul (r.neg.exp.const_add 1)
  · intro x
    simp only [ipw,Pi.mul_apply,inverse,lin]
    fun_prop
  intro c p x
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at p
  have q : 0 ≤ inverse X c.1 x := by unfold inverse;positivity
  have r : 0 ≤ inverse Z c.2 x := by unfold inverse;positivity
  rw [ipw,Pi.mul_apply,abs_of_nonneg (mul_nonneg q r)]
  exact mul_le_mul (dominates _ p.1 _) (dominates _ p.2 _) r (by unfold envelope;positivity)

theorem factor (X : Ω → J → ℝ) (Z : Ω → K → ℝ)
    (a : J → ℝ) (b : K → ℝ) (x : Ω) :
    ipw X Z (a,b) x = (predict X a x * predict Z b x)⁻¹ := by
  simp [ipw,predict,inverse,sigmoid_def,mul_comm]

/-- The design used at prediction may set treatment or mediator columns
to constants. Only that design has to be measurable at baseline. -/
structure Fit (P : @Measure Ω m) (μ : Measure Ξ) (U : ℕ → Ξ → Ω)
    (G : MeasurableSpace Ω) (J : Type) [Fintype J] where
  train : Ω → J → ℝ
  response : Ω → ℝ
  eval : Ω → J → ℝ
  limit : J → ℝ
  estimate : ℕ → Ξ → J → ℝ
  base : ∀ j, Measurable[G] (fun x => eval x j)
  target : @Target Ω J m _ P train response limit
  accurate : Accurate μ train response U estimate

end Logistic

end
end CausalEconometrics.Mediation
