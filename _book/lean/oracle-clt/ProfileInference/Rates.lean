import OracleCLT
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace CausalEconometrics.ProfileInference

open Influence

noncomputable def scale (n : ℕ) := Real.sqrt (Real.sqrt n)

theorem scaleTop : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- The centered cell share or residual sum, divided by n, is smaller
than n^(-1/4) in probability. Pairwise independence suffices here. -/
theorem centeredRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (moment : MemLp (X 0) 2 P)
    (indep : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (center : ∫ ω, X 0 ω ∂P = 0) :
    TendstoInMeasure P (fun n ω => scale n * scoreMean n (fun i => X i ω)) atTop 0 := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have upper := ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := Var[X 0; P] / ε ^ 2)).div_atTop top)
  rw [ENNReal.ofReal_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < scale n := by unfold scale; positivity
  have mom (i) : MemLp (X i) 2 P := (ident i).symm.memLp_iff.mp moment
  have zero : (∫ ω, (∑ i ∈ Finset.range n, X i) ω ∂P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (mom i).integrable (by norm_num))]
    simp [(fun i => (ident i).integral_eq),center]
  have bound := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) (fun i _ => mom i))
    (div_pos (mul_pos hε pos) hs)
  rw [zero,IndepFun.variance_sum (fun i _ => mom i) (fun i _ j _ hij => indep hij)] at bound
  have var : (∑ i ∈ Finset.range n, Var[X i; P]) = n * Var[X 0; P] := by
    simp [fun i => (ident i).variance_eq,nsmul_eq_mul]
  have eq : (n : ℝ) * Var[X 0; P] / (ε * n / scale n)^2 = Var[X 0; P] / ε^2 / Real.sqrt n := by
    rw [div_pow,show scale n ^ 2 = Real.sqrt n by exact Real.sq_sqrt (Real.sqrt_nonneg _)]
    field_simp
    rw [Real.sq_sqrt pos.le, mul_comm]
  rw [var,eq] at bound
  refine (measure_mono ?_).trans bound
  intro ω hw
  simp only [Set.mem_ofPred_eq,Pi.zero_apply,Real.dist_eq,sub_zero,scoreMean,abs_mul,
    abs_div,abs_of_pos hs,abs_of_pos pos,Finset.sum_apply] at hw ⊢
  rwa [div_le_iff₀ hs,mul_comm _ (scale n),← le_div_iff₀ pos,mul_div_assoc]

/-- A single subsequence can control every coordinate of a finite family. -/
theorem simultaneous {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    (X : I → ℕ → Ω → ℝ) (small : ∀ i, TendstoInMeasure P (X i) atTop 0)
    (ns : ℕ → ℕ) (inc : StrictMono ns) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ ω ∂P, ∀ i,
      Tendsto (fun n => X i (ns (sub n)) ω) atTop (𝓝 0) := by
  classical
  suffices aux : ∀ t : Finset I, ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ ω ∂P, ∀ i ∈ t,
      Tendsto (fun n => X i (ns (sub n)) ω) atTop (𝓝 0) by
    simpa using aux Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i t _ ih =>
    obtain ⟨s,hs,old⟩ := ih
    obtain ⟨u,hu,new⟩ := ((small i).comp (inc.tendsto_atTop.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨s ∘ u,hs.comp hu,?_⟩
    filter_upwards [old,new] with ω ho hn
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact hn
    · exact (ho j mem).comp hu.tendsto_atTop

/-- A correctly specified regression with a monotone link. The normal
equations hold for the fitted coefficient. No inverse Gram matrix is used. -/
noncomputable def predictor {I J : Type*} [Fintype J] (x : I → J → ℝ) (b : J → ℝ) (i : I) :=
  ∑ j, b j * x i j

theorem regressionBound {I J : Type*} [Fintype I] [Fintype J]
    (mass err : I → ℝ) (x : I → J → ℝ) (b c : J → ℝ)
    (link : ℝ → ℝ) (k s : ℝ) (hk : 0 < k) (hm : ∀ i, 0 < mass i)
    (slope : ∀ i, k * (predictor x b i - predictor x c i)^2 ≤
      (predictor x b i - predictor x c i) * (link (predictor x b i) - link (predictor x c i)))
    (score : ∀ j, ∑ i, x i j * (mass i * (link (predictor x b i) - link (predictor x c i)) -
      err i) = 0) (i : I) :
    (s * (predictor x b i - predictor x c i))^2 ≤
      (∑ u, (s * err u)^2 / mass u) / (k^2 * mass i) := by
  let d := fun u => predictor x b u - predictor x c u
  let t := fun u => mass u * (link (predictor x b u) - link (predictor x c u)) - err u
  have orth : ∑ u, d u * t u = 0 := by
    simp only [d,predictor,← Finset.sum_sub_distrib,← sub_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc,← Finset.mul_sum]
    have sc (j) : ∑ u, x u j * t u = 0 := score j
    simp [sc]
  have bound (u : I) : k^2 * mass u * (s * d u)^2 ≤
      (s * err u)^2 / mass u + (2*k*s^2) * (d u * t u) := by
    have pos := hm u
    have aux := mul_le_mul_of_nonneg_left (slope u) (show 0 ≤ 2*k*s^2*mass u^2 by positivity)
    rw [← sub_le_iff_le_add,le_div_iff₀ pos]
    dsimp only [d,t]
    nlinarith [sq_nonneg (s * (k*mass u*(predictor x b u - predictor x c u) - err u))]
  have total := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => bound u)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,orth,mul_zero,add_zero] at total
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hk) (hm i)),mul_comm]
  exact (Finset.single_le_sum (f := fun u => k^2 * mass u * (s * d u)^2)
    (fun u _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hm u).le) (sq_nonneg _))
    (Finset.mem_univ i)).trans total

/-- The rate of the predictor follows from centered empirical moments
and a positive limiting mass in every fixed profile. -/
theorem predictorRate {I J : Type*} [Fintype I] [Fintype J]
    (mass err : ℕ → I → ℝ) (x : I → J → ℝ) (b : ℕ → J → ℝ) (c : J → ℝ)
    (link : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (s : ℕ → ℝ)
    (hm : ∀ i, ∃ w : ℝ, 0 < w ∧ Tendsto (fun n => mass n i) atTop (𝓝 w))
    (small : ∀ i, Tendsto (fun n => s n * err n i) atTop (𝓝 0))
    (slope : ∀ᶠ n in atTop, ∀ i, k * (predictor x (b n) i - predictor x c i)^2 ≤
      (predictor x (b n) i - predictor x c i) *
        (link (predictor x (b n) i) - link (predictor x c i)))
    (score : ∀ᶠ n in atTop, ∀ j, ∑ i, x i j *
      (mass n i * (link (predictor x (b n) i) - link (predictor x c i)) - err n i) = 0)
    (i : I) :
    Tendsto (fun n => s n * (predictor x (b n) i - predictor x c i)) atTop (𝓝 0) := by
  choose w pos lim using hm
  have rhs : Tendsto (fun n => ∑ u, (s n * err n u)^2 / mass n u) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun u _ => ((small u).pow 2).div (lim u) (pos u).ne')
  have floor : ∀ᶠ n in atTop, ∀ u, 0 < mass n u :=
    eventually_all.mpr fun u => (lim u).eventually (lt_mem_nhds (pos u))
  have top := (rhs.div ((lim i).const_mul (k^2)) (mul_pos (sq_pos_of_pos hk) (pos i)).ne').sqrt
  rw [zero_div,Real.sqrt_zero] at top
  refine squeeze_zero_norm' ?_ top
  filter_upwards [floor,slope,score] with n h1 h2 h3
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact regressionBound _ _ _ _ _ _ _ _ hk h1 h2 h3 i

private theorem logisticSlopeOrdered {a b ε : ℝ} (lt : a < b) (pos : 0 < ε)
    (lo : ε ≤ Real.sigmoid a) (hi : Real.sigmoid b ≤ 1-ε) :
    ε^2 * (b-a)^2 ≤ (b-a) * (Real.sigmoid b - Real.sigmoid a) ∧
    Real.sigmoid b - Real.sigmoid a ≤ b-a := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
    (fun z => Real.sigmoid z * (1 - Real.sigmoid z)) lt (fun z _ => (Real.hasDerivAt_sigmoid z).continuousAt.continuousWithinAt)
    (fun z _ => Real.hasDerivAt_sigmoid z)
  have left := lo.trans (Real.sigmoid_strictMono ht.1).le
  have right := (Real.sigmoid_strictMono ht.2).le.trans hi
  have low : ε^2 ≤ Real.sigmoid t * (1-Real.sigmoid t) := by
    rw [sq]
    exact mul_le_mul left (by linarith) pos.le (Real.sigmoid_nonneg _)
  have high : Real.sigmoid t * (1-Real.sigmoid t) ≤ 1 := by
    nlinarith [sq_nonneg (Real.sigmoid t),Real.sigmoid_le_one t]
  rw [h] at low high
  have hpos := sub_pos.mpr lt
  have bound := (le_div_iff₀ hpos).mp low
  constructor
  · rw [sq (b-a),← mul_assoc,mul_comm (b-a)]
    exact mul_le_mul_of_nonneg_right bound hpos.le
  · simpa using (div_le_iff₀ hpos).mp high

theorem logisticSlope {a b ε : ℝ} (pos : 0 < ε)
    (ha : Real.sigmoid a ∈ Set.Icc ε (1-ε)) (hb : Real.sigmoid b ∈ Set.Icc ε (1-ε)) :
    ε^2 * (b-a)^2 ≤ (b-a) * (Real.sigmoid b - Real.sigmoid a) ∧
    |Real.sigmoid b - Real.sigmoid a| ≤ |b-a| := by
  rcases lt_trichotomy a b with h|h|h
  · rw [abs_of_pos (sub_pos.mpr (Real.sigmoid_strictMono h)),abs_of_pos (sub_pos.mpr h)]
    exact logisticSlopeOrdered h pos ha.1 hb.2
  · simp [h]
  · obtain ⟨low,high⟩ := logisticSlopeOrdered h pos hb.1 ha.2
    rw [abs_of_neg (sub_neg.mpr (Real.sigmoid_strictMono h)),abs_of_neg (sub_neg.mpr h)]
    constructor <;> linarith

theorem unscale {s d : ℕ → ℝ} (top : Tendsto s atTop atTop)
    (small : Tendsto (fun n => s n * d n) atTop (𝓝 0)) : Tendsto d atTop (𝓝 0) := by
  apply (small.div_atTop top).congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

/-- At a profile of maximal absolute index error, the score equations
bound the fitted probability error by the total imbalance divided by
that profile's mass. The link may flatten far from the true index. -/
theorem maximalError {I J : Type*} [Fintype I] [Fintype J]
    (mass err : I → ℝ) (x : I → J → ℝ) (b c : J → ℝ)
    (link : ℝ → ℝ) (mono : StrictMono link) (hm : ∀ i, 0 < mass i)
    (score : ∀ j, ∑ i, x i j * (mass i * (link (predictor x b i) - link (predictor x c i)) -
      err i) = 0) (i : I)
    (largest : ∀ u, |predictor x b u - predictor x c u| ≤ |predictor x b i - predictor x c i|) :
    mass i * |link (predictor x b i) - link (predictor x c i)| ≤ ∑ u, |err u| := by
  let d := fun u => predictor x b u - predictor x c u
  let delta := fun u => link (predictor x b u) - link (predictor x c u)
  let t := fun u => mass u * delta u - err u
  have orth : ∑ u, d u * t u = 0 := by
    simp only [d,predictor,← Finset.sum_sub_distrib,← sub_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc,← Finset.mul_sum]
    have sc (j) : ∑ u, x u j * t u = 0 := score j
    simp [sc]
  have signed (u) : d u * (mass u * delta u) = |d u| * (mass u * |delta u|) := by
    rcases le_total (predictor x b u) (predictor x c u) with h|h
    · rw [abs_of_nonpos (show d u ≤ 0 from sub_nonpos.mpr h),
        abs_of_nonpos (show delta u ≤ 0 from sub_nonpos.mpr (mono.monotone h))]
      ring
    · rw [abs_of_nonneg (show 0 ≤ d u from sub_nonneg.mpr h),
        abs_of_nonneg (show 0 ≤ delta u from sub_nonneg.mpr (mono.monotone h))]
  simp only [t,mul_sub,Finset.sum_sub_distrib,sub_eq_zero,signed] at orth
  by_cases h : predictor x b i = predictor x c i
  · simp [h,Finset.sum_nonneg (s := Finset.univ) (fun u _ => abs_nonneg (err u))]
  have hi : 0 < |d i| := abs_pos.mpr (sub_ne_zero.mpr h)
  apply le_of_mul_le_mul_left _ hi
  calc
    _ ≤ ∑ u, |d u| * (mass u * |delta u|) :=
      Finset.single_le_sum (f := fun u => |d u| * (mass u * |delta u|))
        (fun u _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hm u).le (abs_nonneg _))) (Finset.mem_univ i)
    _ = ∑ u, d u * err u := orth
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (largest u) (abs_nonneg _)))

/-- Positive limiting profile masses and vanishing score errors force
index consistency. No prior bound on the fitted coefficients is required. -/
theorem predictorConsistent {I J : Type*} [Fintype I] [Fintype J]
    (mass err : ℕ → I → ℝ) (x : I → J → ℝ) (b : ℕ → J → ℝ) (c : J → ℝ)
    (link : ℝ → ℝ) (mono : StrictMono link)
    (hm : ∀ i, ∃ w : ℝ, 0 < w ∧ Tendsto (fun n => mass n i) atTop (𝓝 w))
    (small : ∀ i, Tendsto (fun n => err n i) atTop (𝓝 0))
    (score : ∀ᶠ n in atTop, ∀ j, ∑ i, x i j *
      (mass n i * (link (predictor x (b n) i) - link (predictor x c i)) - err n i) = 0)
    (i : I) : Tendsto (fun n => predictor x (b n) i) atTop (𝓝 (predictor x c i)) := by
  choose w pos lim using hm
  have total : Tendsto (fun n => ∑ u, |err n u|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun u _ => (small u).abs)
  have floor : ∀ᶠ n in atTop, ∀ u, 0 < mass n u :=
    eventually_all.mpr fun u => (lim u).eventually (lt_mem_nhds (pos u))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let lo := fun u => link (predictor x c u) - link (predictor x c u - ε)
  let hi := fun u => link (predictor x c u + ε) - link (predictor x c u)
  have close : ∀ᶠ n in atTop, ∀ u, (∑ j, |err n j|) < mass n u * min (lo u) (hi u) := by
    apply eventually_all.mpr
    intro u
    exact total.eventually_lt ((lim u).mul_const _) (mul_pos (pos u)
      (lt_min (sub_pos.mpr (mono (sub_lt_self _ he))) (sub_pos.mpr (mono (lt_add_of_pos_right _ he)))))
  filter_upwards [floor,close,score] with n hn h eq
  obtain ⟨u,_,large⟩ := Finset.exists_max_image Finset.univ
    (fun j => |predictor x (b n) j - predictor x c j|) ⟨i,Finset.mem_univ i⟩
  have bound := (maximalError _ _ _ _ _ _ mono hn eq u (fun v => large v (Finset.mem_univ v))).trans_lt (h u)
  have near := lt_of_mul_lt_mul_left bound (hn u).le
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (large i (Finset.mem_univ i))
  rw [abs_lt]
  obtain ⟨low,high⟩ := lt_min_iff.mp near
  have lower := (abs_lt.mp low).1
  have upper := (abs_lt.mp high).2
  unfold lo at lower
  unfold hi at upper
  have l : predictor x c u - ε < predictor x (b n) u := mono.lt_iff_lt.mp (by linarith)
  have r : predictor x (b n) u < predictor x c u + ε := mono.lt_iff_lt.mp (by linarith)
  constructor <;> linarith

end CausalEconometrics.ProfileInference
