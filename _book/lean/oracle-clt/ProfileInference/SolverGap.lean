import ProfileInference.Regression

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype K]

/-- The dual includes the row frequency, arm indicator and fitted odds. -/
structure Certificate (x : I → K → ℝ) (y : I → ℝ) (τ : ℝ) (w : I → ℝ)
    (c : K → ℝ) (d : I → ℝ) (ε : ℝ) : Prop where
  box : ∀ i, -τ*w i ≤ d i ∧ d i ≤ (1-τ)*w i
  balance : ∀ j, |columns x d j| ≤ ε
  gap : objective x y τ w c + ∑ i, d i * y i ≤ ε

variable {x : I → K → ℝ} {a y w d : I → ℝ} {c : K → ℝ} {τ L ε : ℝ}

theorem Certificate.compare (h : Certificate x y τ w c d ε) (b : K → ℝ) :
    objective x y τ w c ≤ objective x y τ w b + (1 + ∑ j, |b j|) * ε := by
  have low : ∑ i, d i * (predictor x b i - y i) ≤ objective x y τ w b := by
    apply Finset.sum_le_sum
    intro i _
    simpa [loss] using tieSupport (t := predictor x b i) (m := y i) (h.box i).1 (h.box i).2
  have eq : ∑ i, d i * (predictor x b i - y i) =
      ∑ j, b j * columns x d j - ∑ i, d i * y i := by
    simp only [predictor,columns,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm,mul_comm]
  have cost : -(∑ j, b j * columns x d j) ≤ (∑ j, |b j|) * ε := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.balance j) (abs_nonneg _)
  rw [eq] at low
  linarith [h.gap]

def mass (E : I → (J → ℝ) → ℝ) (a : I → ℝ) (v : (I → ℝ) × (J → ℝ)) (i : I) :=
  v.1 i * a i * odds (E i v.2)

def normalizer (E : I → (J → ℝ) → ℝ) (a : I → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  ∑ i, v.1 i * a i / E i v.2

def computed (E : I → (J → ℝ) → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (c : K → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  (∑ i, v.1 i * a i * numerator L (E i v.2) (y i) (predictor x c i)) / normalizer E a v

variable {E : I → (J → ℝ) → ℝ} {v : (I → ℝ) × (J → ℝ)}

theorem computedEq (hL : 1 ≤ L) (pos : ∀ i, 0 < E i v.2) :
    computed E x a y L c v =
      ((∑ i, v.1 i * a i * (y i / E i v.2)) +
        (L-1/L)*objective x y (level L) (mass E a v) c) / normalizer E a v := by
  rw [computed,objective,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [numeratorEq _ _ _ _ (pos i) hL,mass]
  ring

def Checked (x : I → K → ℝ) (y : I → ℝ) (L : ℝ) (w : I → ℝ) (c : K → ℝ) (ε : ℝ) :=
  L = 1 ∨ ∃ d, Certificate x y (level L) w c d ε

def Best (x : I → K → ℝ) (y : I → ℝ) (L : ℝ) (w : I → ℝ) (b : K → ℝ) :=
  L = 1 ∨ ∀ c, objective x y (level L) w b ≤ objective x y (level L) w c

theorem Checked.bound {b : K → ℝ} (hL : 1 ≤ L) (pos : ∀ i, 0 < E i v.2)
    (ok : Checked x y L (mass E a v) c ε) (best : Best x y L (mass E a v) b) :
    |computed E x a y L c v - computed E x a y L b v| ≤
      |(L-1/L)/normalizer E a v| * (1 + ∑ j, |b j|) * ε := by
  rw [computedEq hL pos,computedEq hL pos,← sub_div,add_sub_add_left_eq_sub,← mul_sub,
    mul_div_right_comm,abs_mul,mul_assoc]
  by_cases he : L = 1
  · simp [he]
  obtain ⟨d,cert⟩ := ok.resolve_left he
  rw [abs_of_nonneg (sub_nonneg.mpr (best.resolve_left he c))]
  exact mul_le_mul_of_nonneg_left (by linarith [cert.compare b]) (abs_nonneg _)

end
end CausalEconometrics.Regression
