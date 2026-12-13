import ProfileInference.RegularCoverage
import Mathlib.Analysis.Calculus.ImplicitContDiff

open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def columns (z : I → J → ℝ) (u : I → ℝ) (j : J) := ∑ i, z i j * u i

def score (z : I → J → ℝ) (a : I → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  columns z (fun i => v.1 i * (prob z v.2 i - a i))

variable {z : I → J → ℝ} {p a : I → ℝ} {b c : J → ℝ}

theorem orthogonal {u : I → ℝ} (h : columns z u = 0) (d : J → ℝ) :
    ∑ i, predictor z d i * u i = 0 := by
  simp only [predictor,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  have eq (j) : ∑ i, z i j * u i = 0 := congrFun h j
  simp [← Finset.mul_sum,eq]

omit [Fintype I] in
theorem predictSub (z : I → J → ℝ) (b c : J → ℝ) (i : I) :
    predictor z (b-c) i = predictor z b i - predictor z c i := by
  simp [predictor,sub_mul,Finset.sum_sub_distrib]

theorem strictLink (x y : ℝ) (ne : x ≠ y) :
    0 < (x-y) * (Real.sigmoid x - Real.sigmoid y) := by
  rcases ne.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.sigmoid_strictMono h))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.sigmoid_strictMono h))

theorem scoreInjective (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor z))
    (equal : score z a (p,b) = score z a (p,c)) : b = c := by
  have bal : columns z (fun i => p i * (prob z b i - prob z c i)) = 0 := by
    funext j
    have eq : score z a (p,b) j - score z a (p,c) j = 0 := by rw [equal,sub_self]
    simp only [score,columns,← Finset.sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right] at eq
    exact eq
  let v := fun i => (predictor z b i - predictor z c i) * (p i * (prob z b i - prob z c i))
  have nz (i) (ne : predictor z b i ≠ predictor z c i) : 0 < v i := by
    unfold v prob
    rw [mul_left_comm]
    exact mul_pos (pos i) (strictLink _ _ ne)
  have nn (i) : 0 ≤ v i := by
    by_cases he : predictor z b i = predictor z c i
    · simp [v,he]
    · exact (nz i he).le
  have tot : ∑ i, v i = 0 := by simpa only [predictSub] using orthogonal bal (b-c)
  apply rank
  funext i
  by_contra bad
  exact (nz i bad).ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp tot i
    (Finset.mem_univ i))

theorem uniqueScore (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor z))
    (hb : score z a (p,b) = 0) (hc : score z a (p,c) = 0) : b = c :=
  scoreInjective pos rank (hb.trans hc.symm)

omit [Fintype I] in
theorem probSmooth (z : I → J → ℝ) (i : I) : ContDiff ℝ 1 (fun b => prob z b i) := by
  apply (contDiff_sigmoid.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).comp
  unfold predictor
  fun_prop

theorem scoreSmooth (z : I → J → ℝ) (a : I → ℝ) : ContDiff ℝ 1 (score z a) := by
  apply contDiff_pi.mpr
  intro j
  have h (i) : ContDiff ℝ 1 (fun v : (I → ℝ) × (J → ℝ) => prob z v.2 i) :=
    (probSmooth z i).comp contDiff_snd
  unfold score columns
  fun_prop

def partialScore (z : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) :=
  (fderiv ℝ (score z a) (p,b)).comp (ContinuousLinearMap.inr ℝ (I → ℝ) (J → ℝ))

/-- Directional form of the weighted logistic information matrix. -/
theorem information (z : I → J → ℝ) (a p : I → ℝ) (b d : J → ℝ) :
    partialScore z a p b d = columns z (fun i =>
      p i * (prob z b i * (1 - prob z b i) * predictor z d i)) := by
  let path := fun t : ℝ => (p,b+t • d)
  have path0 : path 0 = (p,b) := by simp [path]
  have dp : HasDerivAt path (0,d) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) p).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add b)
  have hs := ((scoreSmooth z a).differentiable one_ne_zero (path 0)).hasFDerivAt
  have left := hs.comp_hasDerivAt 0 dp
  rw [path0] at left
  apply left.unique
  apply hasDerivAt_pi.mpr
  intro j
  apply HasDerivAt.fun_sum
  intro i _
  have dx : HasDerivAt (fun t : ℝ => predictor z (b+t • d) i) (predictor z d i) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const (d k)).const_add
      (b k)).mul_const (z i k))
  have de := (Real.hasDerivAt_sigmoid _).comp 0 dx
  simp only [zero_smul,add_zero] at de
  exact ((de.sub_const (a i)).const_mul (p i)).const_mul (z i j)

theorem informationInvertible (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor z))
    (a : I → ℝ) (b : J → ℝ) : (partialScore z a p b).IsInvertible := by
  let A := partialScore z a p b
  have ker (d) (hd : A d = 0) : d = 0 := by
    have eq := orthogonal ((information z a p b d).symm.trans hd) d
    let term := fun i => predictor z d i * (p i * (prob z b i * (1-prob z b i) * predictor z d i))
    have nz (i) (ne : predictor z d i ≠ 0) : 0 < term i := by
      have e : 0 < prob z b i := Real.sigmoid_pos _
      have f : 0 < 1-prob z b i := sub_pos.mpr (Real.sigmoid_lt_one _)
      have h := mul_pos (mul_pos (pos i) (mul_pos e f)) (sq_pos_of_ne_zero ne)
      unfold term
      linarith
    have nn (i) : 0 ≤ term i := by
      by_cases h : predictor z d i = 0
      · simp [term,h]
      · exact (nz i h).le
    apply rank
    funext i
    have hi : predictor z d i = 0 := by
      by_contra bad
      exact (nz i bad).ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp eq i
        (Finset.mem_univ i))
    simp [hi,show predictor z (0 : J → ℝ) i = 0 by simp [predictor]]
  have inj : Function.Injective A.toLinearMap := by
    intro d e h
    exact sub_eq_zero.mp (ker (d-e) (by rw [map_sub,sub_eq_zero]; exact h))
  have sur := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

open Classical in
/-- Select a score root whenever one exists. Zero is a convention for
samples on which the logistic fit has no finite solution. -/
def logit (z : I → J → ℝ) (a p : I → ℝ) :=
  if h : ∃ b, score z a (p,b) = 0 then h.choose else 0

theorem logitEq (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor z))
    (hb : score z a (p,b) = 0) : logit z a p = b := by
  have ex : ∃ d, score z a (p,d) = 0 := ⟨b,hb⟩
  rw [logit,dite_eq_left ex]
  exact uniqueScore pos rank ex.choose_spec hb

structure Logistic (z : I → J → ℝ) (a p : I → ℝ) : Prop where
  positive : ∀ i, 0 < p i
  rank : Function.Injective (predictor z)
  root : ∃ b, score z a (p,b) = 0

theorem Logistic.localFit (h : Logistic z a p) :
    ContDiffAt ℝ 1 (logit z a) p ∧ ∀ᶠ r in 𝓝 p, score z a (r,logit z a r) = 0 := by
  obtain ⟨d,hd⟩ := h.root
  have sm := (scoreSmooth z a).contDiffAt (x := (p,d))
  have inv := informationInvertible h.positive h.rank a d
  have pos : ∀ᶠ r in 𝓝 p, ∀ i, 0 < r i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.positive i))
  have localRoot := sm.eventually_apply_implicitFunction one_ne_zero inv
  have eq : logit z a =ᶠ[𝓝 p] sm.implicitFunction one_ne_zero inv := by
    filter_upwards [pos,localRoot] with r hr hh
    exact logitEq hr h.rank (hh.trans hd)
  refine ⟨(sm.contDiffAt_implicitFunction one_ne_zero inv).congr_of_eventuallyEq eq,?_⟩
  filter_upwards [eq,localRoot] with r he hr
  rw [he,hr,hd]

theorem Logistic.smooth (h : Logistic z a p) : ContDiffAt ℝ 1 (logit z a) p := h.localFit.1

def fittedProb (z : I → J → ℝ) (a : I → ℝ) (i : I) (p : I → ℝ) :=
  prob z (logit z a p) i

theorem Logistic.probability (h : Logistic z a p) (i : I) :
    ContDiffAt ℝ 1 (fittedProb z a i) p := (probSmooth z i).contDiffAt.comp p h.smooth

end
end CausalEconometrics.Regression
