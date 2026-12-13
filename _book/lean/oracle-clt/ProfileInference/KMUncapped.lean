import ProfileInference.KMLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open ATT Influence IPTW

variable {J : Type} [Fintype J]

def size (x : J → ℝ) := ∑ j, |x j|
def raw (x β : J → ℝ) := 1 / sigmoid (∑ j, x j * β j)
def envelope (B : ℝ) (x : J → ℝ) := exp (size x * B) * size x

theorem rawError {β γ : J → ℝ} {B d : ℝ} (x : J → ℝ) (b : ∀ j, |β j|+1 ≤ B)
    (l : ∀ j, |β j - γ j| ≤ d) (a : d ≤ 1) :
    |raw x β - raw x γ| ≤ envelope B x * d := by
  have bound (v : J → ℝ) (k : ℝ) (h : ∀ j, |v j| ≤ k) :
      |∑ j, x j * v j| ≤ size x*k := by
    unfold size
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
  have hb := (neg_le_abs _).trans (bound β B (fun j => by linarith [b j]))
  have hg := (neg_le_abs _).trans (bound γ B (fun j => by
    have h := abs_sub_le (γ j) (β j) 0
    rw [sub_zero,sub_zero,abs_sub_comm (γ j)] at h
    linarith [b j,l j]))
  have diff := bound (fun j => β j - γ j) d l
  simp only [mul_sub,sum_sub_distrib] at diff
  have h := clipBound (u := size x*B) le_rfl le_rfl
    (x := -(∑ j, x j*β j)) (y := -(∑ j, x j*γ j))
  rw [clip,clip,min_eq_right hb,min_eq_right hg,sub_self,abs_zero,zero_add,neg_sub_neg,
    abs_sub_comm (∑ j, x j*γ j)] at h
  simp only [raw,sigmoid_def,one_div,inv_inv,add_sub_add_left_eq_sub,envelope,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left diff (exp_pos _).le)

variable {Z Ω : Type} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω} {U : ℕ → Ω → Z}

theorem uncapped (data : Sample μ P U) (X : Z → J → ℝ) (β : J → ℝ)
    (γ : ℕ → Ω → J → ℝ) (d : ℕ → Ω → ℝ) (z : Z → ℝ) (p : ∀ a, 0 ≤ z a)
    {B : ℝ} (b : ∀ j, |β j|+1 ≤ B)
    (m : Measurable (fun a => z a * envelope B (X a)))
    (i : Integrable (fun a => z a * envelope B (X a)) P)
    (est : ∀ᵐ ω ∂μ, ∀ n j, |β j - γ n ω j| ≤ d n ω)
    (lim : ∀ᵐ ω ∂μ, Tendsto (fun n => d n ω) atTop (𝓝 0)) :
    Learns μ U (fun a => z a * raw (X a) β)
      (fun n i ω => z (U i ω) * raw (X (U i ω)) (γ n ω)) := by
  constructor
  · exact Eventually.of_forall fun ω n j _ => mul_nonneg (p _) (div_nonneg zero_le_one (sigmoid_pos _).le)
  filter_upwards [BLP.Model.strong data m i,est,lim] with ω h l e
  have c := h.mul e
  rw [mul_zero] at c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
  · filter_upwards with n
    unfold deviation scoreMean
    positivity
  filter_upwards [e.eventually_le_const zero_lt_one] with n hn
  unfold deviation scoreMean
  dsimp only
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro j _
  rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_nonneg (p _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (rawError _ b (l n) hn) (p _)

end
end CausalEconometrics.KM
