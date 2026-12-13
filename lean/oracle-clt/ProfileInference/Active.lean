import ProfileInference.Logit

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K]

def objective (x : I → K → ℝ) (y : I → ℝ) (τ : ℝ) (w : I → ℝ) (b : K → ℝ) :=
  ∑ i, w i * loss τ (y i) (predictor x b i)

def minimum (x : I → K → ℝ) (y : I → ℝ) (τ : ℝ) (w : I → ℝ) :=
  sInf (Set.range (objective x y τ w))

variable {x : I → K → ℝ} {w y g : I → ℝ} {τ : ℝ} {b : K → ℝ}

/-- A correction may be made only at positive-weight ties with an
interior slope. The right inverse expresses that these rows span the design. -/
structure Interior (x : I → K → ℝ) (y : I → ℝ) (τ : ℝ) (w : I → ℝ)
    (b : K → ℝ) (g : I → ℝ) (R : (K → ℝ) →L[ℝ] (I → ℝ)) : Prop where
  slopes : ∀ i, Slope τ (y i) (predictor x b i) (g i)
  balance : columns x (fun i => w i * g i) = 0
  right : ∀ d, columns x (R d) = d
  active : ∀ i, (∀ d, R d i = 0) ∨
    (0 < w i ∧ y i = predictor x b i ∧ -τ < g i ∧ g i < 1-τ)

omit [Fintype K] in
theorem attained {f : (K → ℝ) → ℝ} (h : ∀ c, f b ≤ f c) : sInf (Set.range f) = f b :=
  (show IsLeast (Set.range f) (f b) from ⟨⟨b,rfl⟩,by rintro _ ⟨c,rfl⟩; exact h c⟩).csInf_eq

theorem bySupport {u : I → ℝ} (bal : columns x u = 0)
    (lines : ∀ i t, w i * loss τ (y i) (predictor x b i) + u i * (t-predictor x b i) ≤
      w i * loss τ (y i) t) (c : K → ℝ) :
    objective x y τ w b ≤ objective x y τ w c := by
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => lines i (predictor x c i)
  have zero := orthogonal bal (c-b)
  simp only [predictSub,mul_comm _ (u _)] at zero
  rwa [Finset.sum_add_distrib,zero,add_zero] at total

theorem tieSupport {t m r d : ℝ} (lo : -τ*r ≤ d) (hi : d ≤ (1-τ)*r) :
    r * loss τ m m + d * (t-m) ≤ r * loss τ m t := by
  unfold loss
  rw [sub_self,max_self]
  rcases le_total t m with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr h)]
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)]

def adjusted (x : I → K → ℝ) (g : I → ℝ) (R : (K → ℝ) →L[ℝ] (I → ℝ))
    (r : I → ℝ) (i : I) := r i * g i - R (columns x (fun j => r j * g j)) i

variable {R : (K → ℝ) →L[ℝ] (I → ℝ)}

theorem Interior.corrected (h : Interior x y τ w b g R) (r : I → ℝ) :
    columns x (adjusted x g R r) = 0 := by
  funext k
  have eq := congrFun (h.right (columns x (fun i => r i * g i))) k
  simp only [columns] at eq
  simp only [columns,adjusted,mul_sub,Finset.sum_sub_distrib,eq,sub_self,Pi.zero_apply]

theorem Interior.optimal (h : Interior x y τ w b g R) :
    ∀ᶠ r in 𝓝 w, (∀ i, 0 ≤ r i) → ∀ c, objective x y τ r b ≤ objective x y τ r c := by
  have coord (i : I) : ∀ᶠ r in 𝓝 w, 0 ≤ r i → ∀ t,
      r i * loss τ (y i) (predictor x b i) + adjusted x g R r i * (t-predictor x b i) ≤
      r i * loss τ (y i) t := by
    rcases h.active i with none|⟨pos,tie,lo,hi⟩
    · filter_upwards with r
      intro hr t
      rw [adjusted,none,sub_zero]
      linarith [mul_le_mul_of_nonneg_left (support (h.slopes i) t) hr]
    have m : Continuous (fun r => adjusted x g R r i) := by
      unfold adjusted columns
      fun_prop
    have eq : adjusted x g R w i = w i * g i := by simp [adjusted,h.balance]
    have low : -τ * w i < adjusted x g R w i := by
      rw [eq,mul_comm (w i)]
      exact mul_lt_mul_of_pos_right lo pos
    have high : adjusted x g R w i < (1-τ) * w i := by
      rw [eq,mul_comm (w i)]
      exact mul_lt_mul_of_pos_right hi pos
    have l : ∀ᶠ r in 𝓝 w, -τ * r i < adjusted x g R r i :=
      Tendsto.eventually_lt ((continuous_apply i).continuousAt.tendsto.const_mul _)
        m.continuousAt.tendsto low
    have u : ∀ᶠ r in 𝓝 w, adjusted x g R r i < (1-τ)*r i :=
      Tendsto.eventually_lt m.continuousAt.tendsto
        ((continuous_apply i).continuousAt.tendsto.const_mul _) high
    filter_upwards [l,u] with r hl hu
    intro _ t
    rw [tie]
    exact tieSupport hl.le hu.le
  filter_upwards [eventually_all.mpr coord] with r hr
  intro nn
  exact bySupport (h.corrected r) fun i => hr i (nn i)

theorem Interior.stable (h : Interior x y τ w b g R) :
    ∀ᶠ r in 𝓝 w, (∀ i, 0 ≤ r i) → minimum x y τ r = objective x y τ r b :=
  h.optimal.mono fun _ opt nn => attained (opt nn)

end
end CausalEconometrics.Regression
