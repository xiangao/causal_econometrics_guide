import ProfileInference.AIPW

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
open IPWRA (gram weight)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {a p y : I → ℝ} {b c : J → ℝ}

/-- The intercept absorbs the normalizing constant, so that the weighted
control total is the treated total. -/
def odds (x : I → J → ℝ) (b : J → ℝ) (i : I) := Real.exp (predictor x b i)

def moments (x : I → J → ℝ) (a : I → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  columns x (fun i => v.1 i * ((1 - a i) * odds x v.2 i - a i))

def controlMass (x : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) (i : I) :=
  p i * (1 - a i) * odds x b i

def treatedMass (a p : I → ℝ) (i : I) := p i * a i

def share (a p : I → ℝ) := ∑ i, treatedMass a p i

open Classical in
def tilt (x : I → J → ℝ) (a p : I → ℝ) :=
  if h : ∃ b, moments x a (p,b) = 0 then h.choose else 0

omit [Fintype I] in
theorem oddsSmooth (x : I → J → ℝ) (i : I) : ContDiff ℝ 1 (fun b => odds x b i) := by
  unfold odds predictor
  fun_prop

theorem smoothMoments (x : I → J → ℝ) (a : I → ℝ) :
    ContDiff ℝ 1 (moments x a) := by
  apply contDiff_pi.mpr
  intro j
  have h (i) : ContDiff ℝ 1 (fun v : (I → ℝ) × (J → ℝ) => odds x v.2 i) :=
    (oddsSmooth x i).comp contDiff_snd
  unfold moments columns
  fun_prop

theorem jacobian (x : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) :
    (fderiv ℝ (moments x a) (p,b)).comp (ContinuousLinearMap.inr ℝ (I → ℝ) (J → ℝ)) =
      gram x (controlMass x a p b) := by
  apply ContinuousLinearMap.ext
  intro d
  rw [IPWRA.gramApply]
  let path := fun t : ℝ => (p,line b d t)
  have dp : HasDerivAt path (0,d) 0 := (hasDerivAt_const (0:ℝ) p).prodMk (lineDeriv b d)
  have hs := ((smoothMoments x a).differentiable one_ne_zero (p,b)).hasFDerivAt
  have left := hs.comp_hasDerivAt_of_eq 0 dp (by simp [path,atZero])
  apply left.unique
  apply hasDerivAt_pi.mpr
  intro j
  apply HasDerivAt.fun_sum
  intro i _
  have dx : HasDerivAt (fun t => predictor x (line b d t) i) (predictor x d i) 0 :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.mp (lineDeriv b d) k).mul_const _
  have de := dx.exp
  rw [atZero] at de
  convert! ((((de.const_mul (1-a i)).sub_const (a i)).const_mul (p i)).const_mul (x i j)) using 1
  unfold controlMass odds
  ring

theorem momentsInjective (pos : ∀ i, 0 < p i) (bin : ∀ i, a i = 0 ∨ a i = 1)
    (rank : (gram x (controlMass x a p b)).IsInvertible)
    (same : moments x a (p,c) = moments x a (p,b)) : c = b := by
  have eq : columns x (fun i => p i * (1-a i) * (odds x c i - odds x b i)) = 0 := by
    rw [← sub_eq_zero.mpr same]
    funext j
    simp only [moments,columns,Pi.sub_apply,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let t := fun i => predictor x (c-b) i * (p i * (1-a i) * (odds x c i - odds x b i))
  have strict (i) (hi : a i = 0) (ne : predictor x c i ≠ predictor x b i) : 0 < t i := by
    unfold t odds
    rw [predictSub,hi,sub_zero,mul_one,mul_left_comm]
    apply mul_pos (pos i)
    rcases ne.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.exp_strictMono h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.exp_strictMono h))
  have nn (i) : 0 ≤ t i := by
    rcases bin i with h|h
    · by_cases he : predictor x c i = predictor x b i
      · simp [t,predictSub,he]
      exact (strict i h he).le
    · simp [t,h]
  have all := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp (orthogonal eq (c-b))
  have ker : gram x (controlMass x a p b) (c-b) = 0 := by
    rw [IPWRA.gramApply]
    funext j
    apply Finset.sum_eq_zero
    intro i _
    rcases bin i with h|h
    · have he : predictor x c i = predictor x b i := by
        by_contra bad
        exact (strict i h bad).ne' (all i (Finset.mem_univ _))
      simp [predictSub,he]
    · simp [controlMass,h]
  exact sub_eq_zero.mp (by rw [← rank.inverse_apply_self (c-b),ker,map_zero])

theorem uniqueTilt (pos : ∀ i, 0 < p i) (bin : ∀ i, a i = 0 ∨ a i = 1)
    (root : moments x a (p,b) = 0) (rank : (gram x (controlMass x a p b)).IsInvertible)
    (other : moments x a (p,c) = 0) : c = b :=
  momentsInjective pos bin rank (other.trans root.symm)

theorem tiltEq (pos : ∀ i, 0 < p i) (bin : ∀ i, a i = 0 ∨ a i = 1)
    (root : moments x a (p,b) = 0) (rank : (gram x (controlMass x a p b)).IsInvertible) :
    tilt x a p = b := by
  have ex : ∃ d, moments x a (p,d) = 0 := ⟨_,root⟩
  rw [tilt,dite_eq_left ex]
  exact uniqueTilt pos bin root rank ex.choose_spec

structure Model (x : I → J → ℝ) (a p : I → ℝ) : Prop where
  positive : ∀ i, 0 < p i
  binary : ∀ i, a i = 0 ∨ a i = 1
  intercept : IPWRA.Includes x 1
  mass : 0 < share a p
  first : (gram x (treatedMass a p)).IsInvertible
  feasible : ∃ b, moments x a (p,b) = 0 ∧ (gram x (controlMass x a p b)).IsInvertible

theorem Model.localFit (h : Model x a p) :
    ContDiffAt ℝ 1 (tilt x a) p ∧ ∀ᶠ q in 𝓝 p,
      moments x a (q,tilt x a q) = 0 ∧ (gram x (controlMass x a q (tilt x a q))).IsInvertible := by
  obtain ⟨b,hb,rank⟩ := h.feasible
  have inv := rank
  rw [← jacobian] at inv
  have sm := (smoothMoments x a).contDiffAt (x := (p,b))
  let B := sm.implicitFunction one_ne_zero inv
  have db : ContDiffAt ℝ 1 B p := sm.contDiffAt_implicitFunction one_ne_zero inv
  have beq : B p = b := sm.implicitFunction_apply_self one_ne_zero inv
  have g : ContDiffAt ℝ 1 (fun q => gram x (controlMass x a q (B q))) p := by
    apply ContDiffAt.sum
    intro i _
    exact (((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const).mul
      ((oddsSmooth x i).contDiffAt.comp p db)).smul contDiffAt_const
  have full : (gram x (controlMass x a p (B p))).IsInvertible := by rwa [beq]
  have pos : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.positive i))
  have near : ∀ᶠ q in 𝓝 p, tilt x a q = B q ∧ moments x a (q,B q) = 0 ∧
      (gram x (controlMass x a q (B q))).IsInvertible := by
    filter_upwards [pos,sm.eventually_apply_implicitFunction one_ne_zero inv,
      g.continuousAt.eventually full.eventually_nhds] with q hp hr hg
    exact ⟨tiltEq hp h.binary (hr.trans hb) hg,hr.trans hb,hg⟩
  refine ⟨db.congr_of_eventuallyEq (near.mono fun _ r => r.1),?_⟩
  filter_upwards [near] with q hq
  rw [hq.1]
  exact hq.2

end
end CausalEconometrics.Entropy
