import ProfileInference.Correction

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace CausalEconometrics.ProfileInference

open Influence
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One subject's contribution to an arm-specific mean. -/
def arm (a y p m : ℝ) : ℝ := m + a * (y - m) / p

def cell (n : ℕ) (x : ℕ → I) (f : ℕ → ℝ) (u : I) : ℝ :=
  scoreMean n (fun i => if x i = u then f i else 0)

def residual (x : ℕ → I) (a y : ℕ → ℝ) (m : I → ℝ) (i : ℕ) :=
  a i * (y i - m (x i))

def imbalance (x : ℕ → I) (a : ℕ → ℝ) (p : I → ℝ) (i : ℕ) :=
  p (x i) - a i

def gap (x : ℕ → I) (a y : ℕ → ℝ) (p m q f : I → ℝ) (i : ℕ) :=
  arm (a i) (y i) (q (x i)) (f (x i)) - arm (a i) (y i) (p (x i)) (m (x i))

theorem meanByCell (n : ℕ) (x : ℕ → I) (g : ℕ → ℝ) :
    scoreMean n g = ∑ u, cell n x g u := by
  simp only [cell,scoreMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] in
theorem cellMeanGap (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p m q f : I → ℝ)
    (u : I) (hq : q u ≠ 0) (hp : p u ≠ 0) :
    cell n x (gap x a y p m q f) u =
      cell n x (fun _ => 1) u * (q u-p u) * (f u-m u) / q u +
      cell n x (imbalance x a p) u * (f u-m u) / q u +
      cell n x (residual x a y m) u * (p u-q u) / (p u*q u) := by
  simp only [cell,scoreMean,div_mul_eq_mul_div,div_right_comm]
  simp only [Finset.sum_mul,Finset.sum_div]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u
  · simp only [gap,arm,h,ite_true,imbalance,residual]
    by_cases hn : n = 0
    · simp [hn]
    have pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring
  · simp [h]

omit [Fintype I] in
theorem cellSquareGap (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p m q f : I → ℝ)
    (u : I) (binary : ∀ i, a i = 0 ∨ a i = 1) (hq : q u ≠ 0) (hp : p u ≠ 0) :
    let d := f u - m u
    let v := 1/q u - 1/p u
    cell n x (fun i => (gap x a y p m q f i)^2) u =
      cell n x (fun _ => 1) u * d^2 +
      cell n x a u * (d^2 * ((1/q u)^2 - 2/q u)) +
      cell n x (residual x a y m) u * (2*d*v*(1-1/q u)) +
      cell n x (fun i => (residual x a y m i)^2) u * v^2 := by
  intro d v
  simp only [cell,scoreMean,div_mul_eq_mul_div,← add_div,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u
  · simp only [gap,arm,h,ite_true,residual,d,v]
    rcases binary i with hi|hi <;> rw [hi] <;> field_simp <;> ring
  · simp [h]

/-- The score equations in profile coordinates. Signs correspond to
p minus treatment and observed minus expected arm outcomes. -/
structure Fits {J L : Type*} [Fintype J] [Fintype L]
    (x : ℕ → I) (a y : ℕ → ℝ) (n : ℕ)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c : L → ℝ) : Prop where
  logit : ∀ j, ∑ u, z u j * (cell n x (fun _ => 1) u * Real.sigmoid (predictor z b u) -
      cell n x a u) = 0
  ols : ∀ j, ∑ u, w u j * (cell n x a u * predictor w c u -
      cell n x (fun i => a i * y i) u) = 0

omit [Fintype I] in
theorem cellBalance (n : ℕ) (x : ℕ → I) (a : ℕ → ℝ) (p : I → ℝ) (u : I) :
    cell n x (imbalance x a p) u = cell n x (fun _ => 1) u * p u - cell n x a u := by
  simp only [cell,scoreMean,div_mul_eq_mul_div,← sub_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u <;> simp [imbalance,h]

omit [Fintype I] in
theorem cellResidual (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (m : I → ℝ) (u : I) :
    cell n x (residual x a y m) u =
      cell n x (fun i => a i * y i) u - cell n x a u * m u := by
  simp only [cell,scoreMean,div_mul_eq_mul_div,← sub_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = u <;> simp [residual,h,mul_sub]

def clip (ε t : ℝ) := min (max t ε) (1-ε)

theorem clipGap (ε p q : ℝ) (ok : p ∈ Set.Icc ε (1-ε)) : |clip ε q - p| ≤ |q-p| := by
  obtain ⟨lo,hi⟩ := ok
  unfold clip
  rw [abs_le]
  constructor
  · have lower := neg_abs_le (q-p)
    exact le_sub_iff_add_le.mpr (le_min (by linarith [le_max_left q ε]) (by linarith [abs_nonneg (q-p)]))
  · rw [sub_le_iff_le_add]
    exact (min_le_left _ _).trans (max_le (by linarith [le_abs_self (q-p)]) (by linarith [abs_nonneg (q-p)]))

omit [Fintype I] in
/-- A fixed profile's contribution to the scaled mean and second moment
of the score error. Each limit is pathwise along the same subsequence. -/
theorem cellGapLimits (x : ℕ → I) (a y : ℕ → ℝ) (binary : ∀ i, a i = 0 ∨ a i = 1)
    (p m : I → ℝ) (q f : ℕ → I → ℝ) (u : I) (hp : 0 < p u)
    (ns : ℕ → ℕ) (inc : StrictMono ns)
    (mass count second : ℝ)
    (hm : Tendsto (fun n => cell (ns n) x (fun _ => 1) u) atTop (𝓝 mass))
    (hc : Tendsto (fun n => cell (ns n) x a u) atTop (𝓝 count))
    (hv : Tendsto (fun n => cell (ns n) x (fun i => (residual x a y m i)^2) u) atTop (𝓝 second))
    (hb : Tendsto (fun n => scale (ns n) * cell (ns n) x (imbalance x a p) u) atTop (𝓝 0))
    (hr : Tendsto (fun n => scale (ns n) * cell (ns n) x (residual x a y m) u) atTop (𝓝 0))
    (hq : Tendsto (fun n => scale (ns n) * (q n u-p u)) atTop (𝓝 0))
    (hf : Tendsto (fun n => scale (ns n) * (f n u-m u)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (ns n) * cell (ns n) x (gap x a y p m (q n) (f n)) u)
      atTop (𝓝 0) ∧
    Tendsto (fun n => cell (ns n) x (fun i => (gap x a y p m (q n) (f n) i)^2) u)
      atTop (𝓝 0) := by
  have top := scaleTop.comp inc.tendsto_atTop
  have prob : Tendsto (fun n => q n u) atTop (𝓝 (p u)) := by
    simpa using (unscale top hq).add_const (p u)
  have pred := unscale top hf
  have res := unscale top hr
  have nz : ∀ᶠ n in atTop, q n u ≠ 0 := (prob.eventually (lt_mem_nhds hp)).mono fun _ h => ne_of_gt h
  constructor
  · have bound := ((((hm.mul hq).mul hf).div prob hp.ne').add
      ((hb.mul hf).div prob hp.ne')).add
      ((hr.mul hq.neg).div (prob.const_mul (p u)) (mul_pos hp hp).ne')
    simp only [mul_zero,zero_div,neg_zero,add_zero] at bound
    apply bound.congr'
    filter_upwards [nz] with n hn
    rw [cellMeanGap _ _ _ _ _ _ _ _ _ hn hp.ne']
    simp only [scale,Pi.div_apply]
    conv_rhs => lhs; rw [← Real.mul_self_sqrt (Real.sqrt_nonneg (ns n))]
    ring
  · have inv := (tendsto_const_nhds (x := (1 : ℝ))).div prob hp.ne'
    have diff := inv.sub_const (1/p u)
    have bound := (((hm.mul (pred.pow 2)).add (hc.mul ((pred.pow 2).mul
      ((inv.pow 2).sub ((tendsto_const_nhds (x := (2 : ℝ))).div prob hp.ne'))))).add
      (res.mul ((((pred.const_mul 2).mul diff).mul (inv.const_sub 1))))).add
      (hv.mul (diff.pow 2))
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at bound
    apply bound.congr'
    filter_upwards [nz] with n hn
    exact (cellSquareGap _ _ _ _ _ _ _ _ _ binary hn hp.ne').symm

variable {J L : Type*} [Fintype J] [Fintype L]

def prob (z : I → J → ℝ) (b : J → ℝ) (u : I) := Real.sigmoid (predictor z b u)

def fittedProb (ε : ℝ) (z : I → J → ℝ) (b : J → ℝ) (u : I) := clip ε (prob z b u)

omit [DecidableEq I] in
/-- A fixed finite array of real logits gives a common interior
margin, even if the estimator does no clipping. -/
theorem interiorMargin (z : I → J → ℝ) (b : J → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, δ < prob z b u ∧ prob z b u < 1-δ := by
  have bound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u, δ < prob z b u ∧ prob z b u < 1-δ := by
    apply eventually_all.mpr
    intro u
    have h1 : 0 < prob z b u := Real.sigmoid_pos _
    have h2 : 0 < 1 - prob z b u := sub_pos.mpr (Real.sigmoid_lt_one _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min h1 h2))] with δ h
    change δ < min (prob z b u) (1-prob z b u) at h
    exact ⟨(lt_min_iff.mp h).1,by linarith [(lt_min_iff.mp h).2]⟩
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (pos.and bound).exists

/-- Scaled mean estimating equations along a sequence of sample sizes.
The coefficients are indexed by the position in the sequence. -/
structure FitLimits (x : ℕ → I) (a y : ℕ → ℝ) (ns : ℕ → ℕ)
    (z : I → J → ℝ) (w : I → L → ℝ) (β : ℕ → J → ℝ) (γ : ℕ → L → ℝ) : Prop where
  logit : ∀ j, Tendsto (fun n => scale (ns n) * ∑ u, z u j *
    (cell (ns n) x (fun _ => 1) u * prob z (β n) u - cell (ns n) x a u)) atTop (𝓝 0)
  ols : ∀ j, Tendsto (fun n => scale (ns n) * ∑ u, w u j *
    (cell (ns n) x a u * predictor w (γ n) u -
      cell (ns n) x (fun i => a i * y i) u)) atTop (𝓝 0)

theorem Fits.limits {x : ℕ → I} {a y : ℕ → ℝ} {ns : ℕ → ℕ}
    {z : I → J → ℝ} {w : I → L → ℝ} {β : ℕ → J → ℝ} {γ : ℕ → L → ℝ}
    (fits : ∀ᶠ n in atTop, Fits x a y (ns n) z w (β n) (γ n)) :
    FitLimits x a y ns z w β γ := by
  constructor
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [fits] with n hn
    rw [show ∑ u, z u j * (cell (ns n) x (fun _ => 1) u * prob z (β n) u -
      cell (ns n) x a u) = 0 from hn.logit j,mul_zero]
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [fits] with n hn
    rw [hn.ols j,mul_zero]

/-- Pathwise transfer from the two regression equations to both
requirements on the empirical score. Profiles may be empty at early n. -/
theorem armLimitsApprox (x : ℕ → I) (a y : ℕ → ℝ) (binary : ∀ i, a i = 0 ∨ a i = 1)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c : L → ℝ)
    (β : ℕ → J → ℝ) (γ : ℕ → L → ℝ) (ns : ℕ → ℕ) (inc : StrictMono ns)
    (ε : ℝ)
    (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (fits : FitLimits x a y ns z w β γ)
    (mass : ∀ u, ∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell (ns n) x (fun _ => 1) u) atTop (𝓝 v))
    (count : ∀ u, ∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell (ns n) x a u) atTop (𝓝 v))
    (second : ∀ u, ∃ v : ℝ, Tendsto (fun n => cell (ns n) x
      (fun i => (residual x a y (predictor w c) i)^2) u) atTop (𝓝 v))
    (balance : ∀ u, Tendsto (fun n => scale (ns n) *
      cell (ns n) x (imbalance x a (prob z b)) u) atTop (𝓝 0))
    (resid : ∀ u, Tendsto (fun n => scale (ns n) *
      cell (ns n) x (residual x a y (predictor w c)) u) atTop (𝓝 0)) :
    let D := fun n => gap x a y (prob z b) (predictor w c) (fittedProb ε z (β n)) (predictor w (γ n))
    Tendsto (fun n => Real.sqrt (ns n) * scoreMean (ns n) (D n)) atTop (𝓝 0) ∧
    Tendsto (fun n => scoreMean (ns n) (fun i => (D n i)^2)) atTop (𝓝 0) := by
  intro D
  obtain ⟨ro,so,eo⟩ := scoreCorrection w (fun n u => cell (ns n) x a u * predictor w (γ n) u -
    cell (ns n) x (fun i => a i * y i) u) (fun n => scale (ns n)) fits.ols
  obtain ⟨rp,sp,ep⟩ := scoreCorrection z (fun n u => cell (ns n) x (fun _ => 1) u *
    prob z (β n) u - cell (ns n) x a u) (fun n => scale (ns n)) fits.logit
  have out := predictorRate (fun n => cell (ns n) x a)
    (fun n u => cell (ns n) x (residual x a y (predictor w c)) u + ro n u)
    w γ c id 1 one_pos (fun n => scale (ns n)) count
    (fun u => by simpa only [mul_add,add_zero] using (resid u).add (so u))
    (Eventually.of_forall fun _ _ => by simp [sq]) (by
      refine Eventually.of_forall fun n j => ?_
      convert eo n j using 1
      apply Finset.sum_congr rfl
      intro u _
      rw [cellResidual]
      dsimp
      ring)
  obtain ⟨δ,pos,margin⟩ := interiorMargin z b
  have raw (u) : prob z b u ∈ Set.Icc δ (1-δ) :=
    ⟨(margin u).1.le,(margin u).2.le⟩
  let e := fun n u => rp n u - cell (ns n) x (imbalance x a (prob z b)) u
  have small (u) : Tendsto (fun n => scale (ns n) * e n u) atTop (𝓝 0) := by
    simpa only [e,mul_sub,sub_zero] using (sp u).sub (balance u)
  have eq : ∀ᶠ n in atTop, ∀ j, ∑ u, z u j * (cell (ns n) x (fun _ => 1) u *
      (Real.sigmoid (predictor z (β n) u) - Real.sigmoid (predictor z b u)) - e n u) = 0 := by
    refine Eventually.of_forall fun n j => ?_
    convert ep n j using 1
    apply Finset.sum_congr rfl
    intro u _
    unfold e
    rw [cellBalance]
    unfold prob
    ring
  have consistent := predictorConsistent (fun n => cell (ns n) x (fun _ => 1))
    e z β b Real.sigmoid Real.sigmoid_strictMono mass
    (fun u => unscale (scaleTop.comp inc.tendsto_atTop) (small u)) eq
  have bounded : ∀ᶠ n in atTop, ∀ u, prob z (β n) u ∈ Set.Icc δ (1-δ) := by
    apply eventually_all.mpr
    intro u
    have lim : Tendsto (fun n => prob z (β n) u) atTop (𝓝 (prob z b u)) :=
      (Real.hasDerivAt_sigmoid _).continuousAt.tendsto.comp (consistent u)
    exact lim.eventually (Icc_mem_nhds (margin u).1 (margin u).2)
  have eta := predictorRate (fun n => cell (ns n) x (fun _ => 1)) e
    z β b Real.sigmoid (δ^2) (sq_pos_of_pos pos) (fun n => scale (ns n)) mass small (by
      filter_upwards [bounded] with n hn u
      exact (logisticSlope pos (raw u) (hn u)).1) eq
  have pq (u) : Tendsto (fun n => scale (ns n) * (fittedProb ε z (β n) u - prob z b u))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (eta u))
    filter_upwards [bounded] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left ((clipGap _ _ _ (overlap u)).trans
      (logisticSlope pos (raw u) (hn u)).2) (abs_nonneg _)
  choose m _ hm using mass
  choose t _ ht using count
  choose v hv using second
  have limits (u) := cellGapLimits x a y binary (prob z b) (predictor w c)
    (fun n => fittedProb ε z (β n)) (fun n => predictor w (γ n)) u (Real.sigmoid_pos _)
    ns inc (m u) (t u) (v u) (hm u) (ht u) (hv u) (balance u) (resid u) (pq u) (out u)
  constructor
  · simp_rw [meanByCell _ x (D _),Finset.mul_sum]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun u _ => (limits u).1)
  · simp_rw [meanByCell _ x (fun i => (D _ i)^2)]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun u _ => (limits u).2)

/-- Pathwise transfer from the two regression equations to both
requirements on the empirical score. Profiles may be empty at early n. -/
theorem armLimits (x : ℕ → I) (a y : ℕ → ℝ) (binary : ∀ i, a i = 0 ∨ a i = 1)
    (z : I → J → ℝ) (w : I → L → ℝ) (b : J → ℝ) (c : L → ℝ)
    (β : ℕ → J → ℝ) (γ : ℕ → L → ℝ) (ns : ℕ → ℕ) (inc : StrictMono ns)
    (ε : ℝ)
    (overlap : ∀ u, prob z b u ∈ Set.Icc ε (1-ε))
    (fits : ∀ᶠ n in atTop, Fits x a y (ns n) z w (β n) (γ n))
    (mass : ∀ u, ∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell (ns n) x (fun _ => 1) u) atTop (𝓝 v))
    (count : ∀ u, ∃ v : ℝ, 0 < v ∧ Tendsto (fun n => cell (ns n) x a u) atTop (𝓝 v))
    (second : ∀ u, ∃ v : ℝ, Tendsto (fun n => cell (ns n) x
      (fun i => (residual x a y (predictor w c) i)^2) u) atTop (𝓝 v))
    (balance : ∀ u, Tendsto (fun n => scale (ns n) *
      cell (ns n) x (imbalance x a (prob z b)) u) atTop (𝓝 0))
    (resid : ∀ u, Tendsto (fun n => scale (ns n) *
      cell (ns n) x (residual x a y (predictor w c)) u) atTop (𝓝 0)) :
    let D := fun n => gap x a y (prob z b) (predictor w c) (fittedProb ε z (β n)) (predictor w (γ n))
    Tendsto (fun n => Real.sqrt (ns n) * scoreMean (ns n) (D n)) atTop (𝓝 0) ∧
    Tendsto (fun n => scoreMean (ns n) (fun i => (D n i)^2)) atTop (𝓝 0) := by
  exact armLimitsApprox x a y binary z w b c β γ ns inc ε overlap (Fits.limits fits)
    mass count second balance resid

end
end CausalEconometrics.ProfileInference
