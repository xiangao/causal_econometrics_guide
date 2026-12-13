import ProfileInference.Active

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- e is the fitted arm probability on each row, as a function of the
whole frequency table. The denominator need not equal one. -/
def weights (e : I → (I → ℝ) → ℝ) (a p : I → ℝ) (i : I) :=
  p i * a i * odds (e i p)

def base (e : I → (I → ℝ) → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * a i * (y i / e i p)

def denom (e : I → (I → ℝ) → ℝ) (a p : I → ℝ) := ∑ i, p i * a i / e i p

def armValue (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  (base e a y p + (L-1/L) * minimum x y (level L) (weights e a p)) / denom e a p

variable {z : I → J → ℝ} {x : I → K → ℝ} {p a y : I → ℝ} {L : ℝ}
    {e : I → (I → ℝ) → ℝ} {b : K → ℝ}

/-- Exact correspondence with the residual numerator and inverse-weight
normalization of qb_upper for any weighted regression minimizer. -/
theorem residualFormula (hL : 1 ≤ L) (pos : ∀ i, 0 < e i p)
    (opt : ∀ c, objective x y (level L) (weights e a p) b ≤
      objective x y (level L) (weights e a p) c) :
    armValue e x a y L p =
      (∑ i, p i * a i * numerator L (e i p) (y i) (predictor x b i)) / denom e a p := by
  rw [armValue,minimum,attained opt]
  congr 1
  rw [base,objective,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [numeratorEq _ _ _ _ (pos i) hL,weights]
  ring

structure ArmLaw (e : I → (I → ℝ) → ℝ) (a p : I → ℝ) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 1 (e i) p
  interior : ∀ i, 0 < e i p ∧ e i p < 1
  positive : ∀ i, 0 < p i
  binary : ∀ i, a i = 0 ∨ a i = 1
  arm : ∃ i, a i = 1

def Stable (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  L = 1 ∨ ∃ b g R, Interior x y (level L) (weights e a p) b g R

theorem ArmLaw.denomPos (h : ArmLaw e a p) : 0 < denom e a p := by
  obtain ⟨i,hi⟩ := h.arm
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · have nn : 0 ≤ a j := by rcases h.binary j with he|he <;> simp [he]
    exact div_nonneg (mul_nonneg (h.positive j).le nn) (h.interior j).1.le
  · rw [hi,mul_one]
    exact div_pos (h.positive i) (h.interior i).1

theorem ArmLaw.weightSmooth (h : ArmLaw e a p) (i : I) :
    ContDiffAt ℝ 1 (fun r => weights e a r i) p := by
  have m := h.smooth i
  have smooth : ContDiffAt ℝ 1 (fun r => odds (e i r)) p :=
    (contDiffAt_const.sub m).fun_div m (h.interior i).1.ne'
  exact ((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const).mul smooth

theorem ArmLaw.nonnegative (h : ArmLaw e a p) :
    ∀ᶠ r in 𝓝 p, ∀ i, 0 ≤ weights e a r i := by
  apply eventually_all.mpr
  intro i
  rcases h.binary i with ha|ha
  · simp [weights,ha]
  have w : 0 < weights e a p i := by
    rw [weights,ha,mul_one,odds]
    exact mul_pos (h.positive i) (div_pos (sub_pos.mpr (h.interior i).2) (h.interior i).1)
  exact ((h.weightSmooth i).continuousAt.eventually (lt_mem_nhds w)).mono fun _ hw => le_of_lt hw

theorem ArmLaw.rewardSmooth (h : ArmLaw e a p) (stable : Stable e x a y L p) :
    ContDiffAt ℝ 1 (fun r => (L-1/L) * minimum x y (level L) (weights e a r)) p := by
  rcases stable with eq|⟨c,g,R,cert⟩
  · subst L
    simp only [div_one,sub_self,zero_mul]
    exact contDiffAt_const
  have cont : ContinuousAt (weights e a) p :=
    (contDiffAt_pi.mpr h.weightSmooth : ContDiffAt ℝ 1 (weights e a) p).continuousAt
  have sm : ContDiffAt ℝ 1 (fun r => objective x y (level L) (weights e a r) c) p :=
    ContDiffAt.sum fun i _ => (h.weightSmooth i).mul contDiffAt_const
  apply (contDiffAt_const (c := L-1/L) |>.mul sm).congr_of_eventuallyEq
  filter_upwards [cont.eventually cert.stable,h.nonnegative] with r hr nn
  rw [hr nn]

theorem ArmLaw.denomSmooth (h : ArmLaw e a p) :
    ContDiffAt ℝ 1 (denom e a) p :=
    ContDiffAt.sum fun i _ => ((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul
      contDiffAt_const).fun_div (h.smooth i) (h.interior i).1.ne'

theorem ArmLaw.ofSmoothLoss (h : ArmLaw e a p)
    (reward : ContDiffAt ℝ 1 (fun r => (L-1/L) * minimum x y (level L) (weights e a r)) p) :
    ContDiffAt ℝ 1 (armValue e x a y L) p := by
  have mass (i) : ContDiffAt ℝ 1 (fun r => r i * a i) p :=
    (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const
  have nom : ContDiffAt ℝ 1 (base e a y) p :=
    ContDiffAt.sum fun i _ =>
      (mass i).mul (contDiffAt_const.fun_div (h.smooth i) (h.interior i).1.ne')
  exact (nom.add reward).fun_div h.denomSmooth h.denomPos.ne'

theorem ArmLaw.valueSmooth (h : ArmLaw e a p) (stable : Stable e x a y L p) :
    ContDiffAt ℝ 1 (armValue e x a y L) p := h.ofSmoothLoss (h.rewardSmooth stable)

def control (z : I → J → ℝ) (a : I → ℝ) (i : I) (p : I → ℝ) :=
  1 - fittedProb z a i p

structure Design (z : I → J → ℝ) (a p : I → ℝ) : Prop extends Logistic z a p where
  binary : ∀ i, a i = 0 ∨ a i = 1
  treated : ∃ i, a i = 1
  untreated : ∃ i, a i = 0

theorem Design.first (h : Design z a p) : ArmLaw (fittedProb z a) a p :=
  ⟨h.toLogistic.probability,fun _ => ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩,
    h.positive,h.binary,h.treated⟩

theorem Design.second (h : Design z a p) : ArmLaw (control z a) (1-a) p := by
  refine ⟨fun i => contDiffAt_const.sub (h.toLogistic.probability i),?_,h.positive,?_,?_⟩
  · intro i
    have he := h.first.interior i
    unfold control
    exact ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  · intro i
    rcases h.binary i with ha|ha <;> simp [ha]
  · obtain ⟨i,hi⟩ := h.untreated
    exact ⟨i,by simp [hi]⟩

/-- Treated upper bound minus control lower bound. The same logistic
fit supplies the probability and its complement. -/
def endpoint (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  armValue (fittedProb z a) x a y L p + armValue (control z a) x (1-a) (-y) L p

structure Regular (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) : Prop where
  level_ok : 1 ≤ L
  treated : Stable (fittedProb z a) x a y L p
  untreated : Stable (control z a) x (1-a) (-y) L p

theorem Regular.smooth (h : Regular z x a y L p) (design : Design z a p) :
    ContDiffAt ℝ 1 (endpoint z x a y L) p :=
  (design.first.valueSmooth h.treated).add (design.second.valueSmooth h.untreated)

end
end CausalEconometrics.Regression
