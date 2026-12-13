import ProfileInference.Refit
import ProfileInference.QuantileTies

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
open ProfileInference.Quantile
noncomputable section

variable {I J : Type*} [Fintype I]

def total (w p : I → ℝ) := ∑ i, p i * w i

def cost (w y : I → ℝ) (τ t : ℝ) := total (fun i => w i * loss τ (y i) t)

/-- The probability level lies in the interior of the CDF jump at q.
Masses are measured relative to the full population. -/
structure Jump (w y : I → ℝ) (τ q : ℝ) (p : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i * w i
  left : total (fun i => w i * below (y i) q) p < τ * total w p
  right : τ * total w p < total (fun i => w i * through (y i) q) p

variable {p w y : I → ℝ} {τ q : ℝ}

theorem totalSmooth (w p : I → ℝ) : ContDiffAt ℝ 1 (total w) p := by
  unfold total
  fun_prop

theorem Jump.minimum (h : Jump w y τ q p) {t : ℝ} (ne : t ≠ q) :
    cost w y τ q p < cost w y τ t p := by
  have line (b : ℝ → ℝ) (hb : ∀ z, Slope τ z q (b z - τ)) :
      cost w y τ q p + (total (fun i => w i * b (y i)) p - τ * total w p) * (t-q) ≤
        cost w y τ t p := by
    unfold cost total
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have l := mul_le_mul_of_nonneg_left (support (hb (y i)) t) (h.nonneg i)
    linarith
  rcases ne.lt_or_gt with lt|lt
  · have hb (z) : Slope τ z q (below z q - τ) := by
      simpa [mixed] using mixedSlope τ 0 z q ⟨le_rfl,zero_le_one⟩
    exact (lt_add_of_pos_right _ (mul_pos_of_neg_of_neg (sub_neg.mpr h.left)
      (sub_neg.mpr lt))).trans_le (line (fun z => below z q) hb)
  · have hb (z) : Slope τ z q (through z q - τ) := by
      simpa [mixed] using mixedSlope τ 1 z q ⟨zero_le_one,le_rfl⟩
    exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h.right)
      (sub_pos.mpr lt))).trans_le (line (fun z => through z q) hb)

variable [Nonempty I]

def best (w y : I → ℝ) (τ : ℝ) (p : I → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => cost w y τ (y i) p)

theorem bestContinuous (w y : I → ℝ) (τ : ℝ) : Continuous (best w y τ) := by
  have ct (i : I) : Continuous (cost w y τ (y i)) :=
    continuous_iff_continuousAt.mpr fun p => (totalSmooth _ p).continuousAt
  have eq : best w y τ = Finset.univ.inf' Finset.univ_nonempty (fun i => cost w y τ (y i)) := by
    funext p
    simp [best,Finset.inf'_apply]
  rw [eq]
  exact Continuous.finset_inf' _ fun i _ => ct i

/-- The minimizing value agrees locally with a fixed linear function,
even for perturbations that are not probability vectors. -/
theorem Jump.stable {k : I} (h : Jump w y τ (y k) p) :
    best w y τ =ᶠ[𝓝 p] cost w y τ (y k) := by
  have all (i : I) : ∀ᶠ r in 𝓝 p, cost w y τ (y k) r ≤ cost w y τ (y i) r := by
    by_cases eq : y i = y k
    · simp [eq]
    have ct (j : I) : ContinuousAt (cost w y τ (y j)) p := (totalSmooth _ p).continuousAt
    exact (Tendsto.eventually_lt (ct k).tendsto (ct i).tendsto (h.minimum eq)).mono
      fun _ hh => hh.le
  filter_upwards [eventually_all.mpr all] with r hr
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ k)) (Finset.le_inf' _ _ fun i _ => hr i)

theorem Jump.smooth {k : I} (h : Jump w y τ (y k) p) : ContDiffAt ℝ 1 (best w y τ) p :=
  (totalSmooth _ p).congr_of_eventuallyEq h.stable

variable [DecidableEq J] [Fintype J]

def group (x : I → J) (u : J) (i : I) : ℝ := if x i = u then 1 else 0

def selected (x : I → J) (a : I → ℝ) (u : J) (i : I) := group x u i * a i

def propensity (x : I → J) (a : I → ℝ) (u : J) (p : I → ℝ) :=
  total (selected x a u) p / total (group x u) p

def contribution (x : I → J) (a y : I → ℝ) (L : ℝ) (u : J) (p : I → ℝ) :=
  let w := selected x a u
  let e := propensity x a u p
  total (fun i => w i * y i) p / e + (L - 1/L) * odds e * best w y (level L) p

/-- Saturated arm bound, including the estimated inverse-weight denominator. -/
def arm (x : I → J) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  (∑ u, contribution x a y L u p) / ∑ u, total (selected x a u) p / propensity x a u p

structure Regular (x : I → J) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) : Prop where
  level_ok : 1 ≤ L
  binary : ∀ i, a i = 0 ∨ a i = 1
  overlap : ∀ u, 0 < total (selected x a u) p ∧ total (selected x a u) p < total (group x u) p
  quantile : L = 1 ∨ ∀ u, ∃ k, Jump (selected x a u) y (level L) (y k) p

variable {x : I → J} {a : I → ℝ} {L : ℝ}

theorem armMeas (x : I → J) (a y : I → ℝ) (L : ℝ) : Measurable (arm x a y L) := by
  have mt (v : I → ℝ) : Measurable (total v) :=
    (continuous_iff_continuousAt.mpr fun p => (totalSmooth v p).continuousAt).measurable
  have mp (u : J) : Measurable (propensity x a u) := (mt _).div (mt _)
  have mb (u : J) := (bestContinuous (selected x a u) y (level L)).measurable
  unfold arm contribution odds
  dsimp only
  fun_prop

omit [Nonempty I] [Fintype J] in
theorem Regular.positive (h : Regular x a y L p) (u : J) : 0 < propensity x a u p :=
  div_pos (h.overlap u).1 ((h.overlap u).1.trans (h.overlap u).2)

theorem Regular.smooth (h : Regular x a y L p) : ContDiffAt ℝ 1 (arm x a y L) p := by
  have ep (u) := (h.positive u).ne'
  have se (u) : ContDiffAt ℝ 1 (propensity x a u) p :=
    (totalSmooth _ p).fun_div (totalSmooth _ p) ((h.overlap u).1.trans (h.overlap u).2).ne'
  have sc (u) : ContDiffAt ℝ 1 (contribution x a y L u) p := by
    rcases h.quantile with eq|jump
    · subst L
      unfold contribution
      simp only [div_one,sub_self,zero_mul,add_zero]
      exact (totalSmooth _ p).fun_div (se u) (ep u)
    obtain ⟨k,hk⟩ := jump u
    have so : ContDiffAt ℝ 1 (fun r => odds (propensity x a u r)) p :=
      (contDiffAt_const.sub (se u)).fun_div (se u) (ep u)
    exact ((totalSmooth _ p).fun_div (se u) (ep u)).add
      ((contDiffAt_const.mul so).mul hk.smooth)
  have : Nonempty J := Nonempty.map x inferInstance
  exact (ContDiffAt.sum (fun u _ => sc u)).fun_div
    (ContDiffAt.sum (fun u _ => (totalSmooth (selected x a u) p).fun_div (se u) (ep u)))
    (Finset.sum_pos (fun u _ => div_pos (h.overlap u).1 (h.positive u)) Finset.univ_nonempty).ne'

/-- The two terms are the arm bounds for y and for the negated outcome.
For the lower endpoint negate the outcome first, then negate the sum. -/
def endpoint (x : I → J) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  arm x a y L p + arm x (1-a) (-y) L p

theorem endpointMeas (x : I → J) (a y : I → ℝ) (L : ℝ) :
    Measurable (endpoint x a y L) := (armMeas _ _ _ _).add (armMeas _ _ _ _)

theorem endpointDerivative (h : Regular x a y L p) (c : Regular x (1-a) (-y) L p) :
    HasStrictFDerivAt (endpoint x a y L) (fderiv ℝ (endpoint x a y L) p) p := by
  have sm : ContDiffAt ℝ 1 (endpoint x a y L) p := h.smooth.add c.smooth
  exact sm.hasStrictFDerivAt (sm.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

omit [Fintype J] in
/-- For every minimizing fitted quantile, the contribution above
equals the weighted sum of the chapter's residual numerators. -/
theorem Regular.numeratorSum (h : Regular x a y L p) (u : J) (t : ℝ)
    (optimal : ∀ z, cost (selected x a u) y (level L) t p ≤ cost (selected x a u) y (level L) z p) :
    contribution x a y L u p = ∑ i, p i * selected x a u i *
      numerator L (propensity x a u p) (y i) t := by
  have risk : (L - 1/L) * odds (propensity x a u p) * best (selected x a u) y (level L) p =
      (L - 1/L) * odds (propensity x a u p) * cost (selected x a u) y (level L) t p := by
    rcases h.quantile with eq|jump
    · simp [eq]
    obtain ⟨k,hk⟩ := jump u
    have eq : t = y k := by
      by_contra ne
      exact (hk.minimum ne).not_ge (optimal (y k))
    rw [eq,hk.stable.eq_of_nhds]
  unfold contribution
  dsimp only
  rw [risk]
  simp only [cost,total,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [numeratorEq _ _ _ _ (h.positive u) h.level_ok]
  ring

theorem armNegOne (x : I → J) (a y p : I → ℝ) :
    arm x a (-y) 1 p = -arm x a y 1 p := by
  simp only [arm,contribution,div_one,sub_self,zero_mul,add_zero,Pi.neg_apply,total,
    mul_neg,Finset.sum_neg_distrib,neg_div]

theorem pointOne (x : I → J) (a y : I → ℝ) :
    -(endpoint x a (-y) 1) = endpoint x a y 1 := by
  funext p
  simp only [Pi.neg_apply,endpoint,neg_neg,armNegOne]
  ring

omit [Nonempty I] in
/-- With saturated propensities the denominator on any table with
overlap equals the sum of row masses, hence one for frequencies. -/
theorem Regular.denominator (h : Regular x a y L p) (hp : Weights p) :
    (∑ u, total (selected x a u) p / propensity x a u p) = 1 := by
  have eq (u) : total (selected x a u) p / propensity x a u p = total (group x u) p := by
    unfold propensity
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (h.overlap u).1.ne']
  simp_rw [eq]
  unfold total
  rw [Finset.sum_comm]
  simpa [group] using hp.total

end
end CausalEconometrics.Bootstrap
