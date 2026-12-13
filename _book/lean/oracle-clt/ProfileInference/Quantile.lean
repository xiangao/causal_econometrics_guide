import ProfileInference.Equations

open Filter
open scoped Topology
namespace CausalEconometrics.ProfileInference.Quantile
open Influence
noncomputable section

def level (L : ℝ) := L / (1 + L)
def odds (e : ℝ) := (1-e)/e
def loss (τ y q : ℝ) := max 0 (q-y) + τ*(y-q)

/-- Admissible slope of the quantile loss as a function of the prediction.
At a tie the whole interval between the one-sided slopes is allowed. -/
def Slope (τ y q g : ℝ) : Prop :=
  -τ ≤ g ∧ g ≤ 1-τ ∧ (y < q → g = 1-τ) ∧ (q < y → g = -τ)

theorem support {τ y q g : ℝ} (h : Slope τ y q g) (t : ℝ) :
    loss τ y q + g * (t-q) ≤ loss τ y t := by
  unfold loss
  have lo := le_max_left (0 : ℝ) (t-y)
  have hi := le_max_right (0 : ℝ) (t-y)
  rcases lt_trichotomy y q with lt|eq|gt
  · rw [h.2.2.1 lt,max_eq_right (sub_nonneg.mpr lt.le)]
    linarith
  · subst y
    rw [sub_self,max_self]
    rcases le_total t q with t1|t2
    · nlinarith [mul_le_mul_of_nonpos_right h.1 (sub_nonpos.mpr t1)]
    · nlinarith [mul_le_mul_of_nonneg_right h.2.1 (sub_nonneg.mpr t2)]
  · rw [h.2.2.2 gt,max_eq_left (sub_nonpos.mpr gt.le)]
    linarith

theorem penalty (τ y t : ℝ) : min τ (1-τ) * |t-y| ≤ loss τ y t := by
  unfold loss
  rcases le_total t y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,max_eq_left (sub_nonpos.mpr h)]
    simpa using mul_le_mul_of_nonneg_right (min_le_left τ (1-τ)) (sub_nonneg.mpr h)
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_right (min_le_right τ (1-τ)) (sub_nonneg.mpr h)]

theorem levelInterior {L : ℝ} (hL : 1 ≤ L) : 0 < min (level L) (1-level L) := by
  have pos : 0 < L := by linarith
  unfold level
  exact lt_min (by positivity) (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))

/-- The R numerator uses the sign of the residual, with multiplier
one at a tie. The weighted loss representation is exact. -/
def numerator (L e y q : ℝ) :=
  (y-q) * (1 + (if q < y then L else if y < q then 1/L else 1) * odds e) + q/e

theorem numeratorEq (L e y q : ℝ) (he : 0 < e) (hL : 1 ≤ L) :
    numerator L e y q = y/e + (L-1/L)*odds e*loss (level L) y q := by
  have pos : 0 < L := by linarith
  unfold numerator odds loss level
  rcases lt_trichotomy q y with lt|eq|gt
  · rw [ite_eq_left lt,max_eq_left (sub_nonpos.mpr lt.le)]
    field_simp
    ring
  · subst q
    simp
  · rw [ite_eq_right gt.not_gt,ite_eq_left gt,max_eq_right (sub_nonneg.mpr gt.le)]
    field_simp
    ring

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def risk (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p : I → ℝ) (τ : ℝ) (q : I → ℝ) :=
  ∑ u, odds (p u) * cell n x (fun i => a i * loss τ (y i) (q u)) u

def ipw (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p : I → ℝ) :=
  ∑ u, cell n x (fun i => a i * y i) u / p u

def upper (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p q : I → ℝ) (L : ℝ) :=
  scoreMean n (fun i => a i * numerator L (p (x i)) (y i) (q (x i))) /
  scoreMean n (fun i => a i / p (x i))

theorem riskRows (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p : I → ℝ) (τ : ℝ) (q : I → ℝ) :
    risk n x a y p τ q =
    scoreMean n (fun i => odds (p (x i)) * (a i * loss τ (y i) (q (x i)))) := by
  rw [meanByCell _ x]
  apply Finset.sum_congr rfl
  intro u _
  simp only [cell,scoreMean,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u <;> simp [h]

theorem ipwRows (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p : I → ℝ) :
    ipw n x a y p = scoreMean n (fun i => a i * y i / p (x i)) := by
  rw [meanByCell _ x]
  apply Finset.sum_congr rfl
  intro u _
  simp only [cell,scoreMean,div_right_comm _ (n : ℝ) (p u),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u <;> simp [h]

theorem upperEq (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p q : I → ℝ) (L : ℝ)
    (pos : ∀ u, 0 < p u) (hL : 1 ≤ L) :
    upper n x a y p q L =
      (ipw n x a y p + (L-1/L) * risk n x a y p (level L) q) /
        ipw n x a (fun _ => 1) p := by
  rw [ipwRows,ipwRows,riskRows]
  unfold upper
  simp only [mul_one,scoreMean,← mul_div_assoc,← add_div,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [numeratorEq _ _ _ _ (pos _) hL]
  ring

def price (n : ℕ) (x : ℕ → I) (a : ℕ → ℝ) (p : I → ℝ) (τ : ℝ) (u : I) :=
  odds (p u) * cell n x a u * min τ (1-τ)

def grad (n : ℕ) (x : ℕ → I) (a g : ℕ → ℝ) (p : I → ℝ) (u : I) :=
  odds (p u) * cell n x (fun i => a i * g i) u

theorem riskLower (n : ℕ) (x : ℕ → I) (a y g : ℕ → ℝ) (p q f : I → ℝ) (τ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ u, 0 ≤ odds (p u))
    (hs : ∀ i, Slope τ (y i) (q (x i)) (g i)) :
    risk n x a y p τ q + ∑ u, grad n x a g p u * (f u - q u) ≤ risk n x a y p τ f := by
  unfold risk grad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp u)
  simp only [cell,scoreMean,div_mul_eq_mul_div,← add_div,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i = u
  · have si := hs i
    rw [h] at si
    simpa only [h,ite_true,mul_add,mul_assoc] using
      mul_le_mul_of_nonneg_left (support si (f u)) (ha i)
  · simp [h]

/-- Near-minimal loss controls prediction distance without bounding
the coefficient space. The weights and benchmark use the same sample. -/
theorem distanceCost (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p q f : I → ℝ) (τ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ u, 0 ≤ odds (p u)) (ht : 0 < min τ (1-τ)) :
    ∑ u, price n x a p τ u * |f u - q u| ≤ risk n x a y p τ f + risk n x a y p τ q := by
  unfold risk price
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [mul_assoc (odds _ * _),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp u)
  simp only [cell,scoreMean,div_mul_eq_mul_div,← add_div,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i = u
  · simp only [h,ite_true,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    have tri := abs_sub_le (f u) (y i) (q u)
    rw [abs_sub_comm (y i)] at tri
    exact (mul_le_mul_of_nonneg_left tri ht.le).trans (by
      rw [mul_add]
      exact add_le_add (penalty _ _ _) (penalty _ _ _))
  · simp [h]

omit [DecidableEq I] in
theorem balancedChange (w : I → J → ℝ) (G : I → ℝ)
    (balance : ∀ j, ∑ u, w u j * G u = 0) (b c : J → ℝ) :
    ∑ u, G u * (predictor w b u - predictor w c u) = 0 := by
  simp only [predictor,← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm (G _),mul_assoc,← Finset.mul_sum,balance,mul_zero,Finset.sum_const_zero]

omit [DecidableEq I] in
theorem errorBound (D H G C : I → ℝ) (positive : ∀ u, 0 < C u)
    (balance : ∑ u, G u * D u = 0) :
    -(∑ u, H u * D u) ≤
      (∑ u, |H u - G u| / C u) * (∑ u, C u * |D u|) := by
  let B := ∑ u, |H u - G u| / C u
  rw [← zero_sub,← balance,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have b : |H u - G u| / C u ≤ B := Finset.single_le_sum
    (f := fun i => |H i - G i| / C i)
    (fun i _ => div_nonneg (abs_nonneg _) (positive i).le) (Finset.mem_univ u)
  rw [← sub_mul,← mul_assoc B]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (positive u)).mp b) (abs_nonneg _)

/-- A finite-sample bound in terms of the benchmark loss, optimization
error, and the discrepancies of the profile slopes from balanced ones. -/
theorem valueBracket (n : ℕ) (x : ℕ → I) (a y g : ℕ → ℝ) (p q f G : I → ℝ) (τ δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ u, 0 ≤ odds (p u)) (ht : 0 < min τ (1-τ))
    (positive : ∀ u, 0 < price n x a p τ u)
    (hs : ∀ i, Slope τ (y i) (q (x i)) (g i))
    (balance : ∑ u, G u * (f u - q u) = 0)
    (near : risk n x a y p τ f ≤ risk n x a y p τ q + δ) :
    let B := ∑ u, |grad n x a g p u - G u| / price n x a p τ u
    let R := risk n x a y p τ q
    R - B * (2*R + δ) ≤ risk n x a y p τ f := by
  intro B R
  have bpos : 0 ≤ B := Finset.sum_nonneg (fun u _ => div_nonneg (abs_nonneg _) (positive u).le)
  have lower := riskLower n x a y g p q f τ ha hp hs
  have cost := distanceCost n x a y p q f τ ha hp ht
  have result := (errorBound (fun u => f u - q u) (grad n x a g p) G (price n x a p τ)
    positive balance).trans (mul_le_mul_of_nonneg_left
      (cost.trans (show risk n x a y p τ f + R ≤ 2*R + δ by unfold R; linarith)) bpos)
  change R + _ ≤ _ at lower
  linarith

theorem fittedRiskLimit (ns : ℕ → ℕ) (x : ℕ → I) (a y g : ℕ → ℝ)
    (p f : ℕ → I → ℝ) (q G C : I → ℝ) (τ R : ℝ) (δ : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ n u, 0 ≤ odds (p n u)) (ht : 0 < min τ (1-τ))
    (hc : ∀ u, 0 < C u)
    (cost : ∀ u, Tendsto (fun n => price (ns n) x a (p n) τ u) atTop (𝓝 (C u)))
    (slopes : ∀ u, Tendsto (fun n => grad (ns n) x a g (p n) u) atTop (𝓝 (G u)))
    (benchmark : Tendsto (fun n => risk (ns n) x a y (p n) τ q) atTop (𝓝 R))
    (hs : ∀ i, Slope τ (y i) (q (x i)) (g i))
    (balance : ∀ n, ∑ u, G u * (f n u - q u) = 0)
    (small : Tendsto δ atTop (𝓝 0))
    (near : ∀ᶠ n in atTop, risk (ns n) x a y (p n) τ (f n) ≤
        risk (ns n) x a y (p n) τ q + δ n) :
    Tendsto (fun n => risk (ns n) x a y (p n) τ (f n)) atTop (𝓝 R) := by
  have discrepancy : Tendsto (fun n => ∑ u, |grad (ns n) x a g (p n) u - G u| /
      price (ns n) x a (p n) τ u) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun u _ => ((slopes u).sub_const (G u)).abs.div (cost u) (hc u).ne')
  have lo := benchmark.sub (discrepancy.mul ((benchmark.const_mul 2).add small))
  have hi := benchmark.add small
  rw [zero_mul,sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _ near
  have pos : ∀ᶠ n in atTop, ∀ u, 0 < price (ns n) x a (p n) τ u :=
    eventually_all.mpr fun u => (cost u).eventually (lt_mem_nhds (hc u))
  filter_upwards [pos,near] with n hn ok
  exact valueBracket _ _ _ _ _ _ _ _ _ _ _ ha (hp n) ht hn hs (balance n) ok

end
end CausalEconometrics.ProfileInference.Quantile
