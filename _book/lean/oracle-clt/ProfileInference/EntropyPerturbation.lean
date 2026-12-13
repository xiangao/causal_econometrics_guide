import ProfileInference.EntropyRows

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression
open IPWRA (gram rhs)
open ProfileInference (predictor)
noncomputable section

abbrev Offset (I J : Type*) := (I → ℝ) × (J → ℝ)

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p : I → ℝ}

def shiftedMoments (x : I → J → ℝ) (a : I → ℝ) (u : Offset I J × (J → ℝ)) :=
  moments x a (u.1.1,u.2) - u.1.2

theorem shiftedSmooth (x : I → J → ℝ) (a : I → ℝ) :
    ContDiff ℝ 2 (shiftedMoments x a) := by
  have m : ContDiff ℝ 2 (moments x a) := by
    apply contDiff_pi.mpr
    intro j
    unfold moments columns odds predictor
    fun_prop
  exact (m.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
    (contDiff_snd.comp contDiff_fst)

private theorem inRight (b : J → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E) :
    HasFDerivAt (fun d : J → ℝ => (r,d)) (ContinuousLinearMap.inr ℝ E (J → ℝ)) b :=
  (hasFDerivAt_const r b (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)

theorem shiftedGram (x : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) :
    (fderiv ℝ (shiftedMoments x a) ((p,0),b)).comp
      (ContinuousLinearMap.inr ℝ (Offset I J) (J → ℝ)) = gram x (controlMass x a p b) := by
  rw [← jacobian]
  have left := ((shiftedSmooth x a).differentiable (by decide) ((p,0),b)).hasFDerivAt
  have right := ((smoothMoments x a).differentiable one_ne_zero (p,b)).hasFDerivAt
  have l := left.comp (f := fun d => ((p,(0:J → ℝ)),d)) b (inRight b (p,(0:J → ℝ)))
  have r := right.comp (f := fun d => (p,d)) b (inRight b p)
  exact l.unique (by simpa only [Function.comp_def,shiftedMoments,sub_zero] using r)

open Classical in
def shiftedTilt (x : I → J → ℝ) (a : I → ℝ) (v : Offset I J) :=
  if h : ∃ b, moments x a (v.1,b) = v.2 then h.choose else 0

theorem tiltZero (x : I → J → ℝ) (a q : I → ℝ) :
    shiftedTilt x a (q,0) = tilt x a q := rfl

/-- A small residual recovers the reported tilt, without an assumption
that the solver selected a coefficient vector close to the true root. -/
theorem Model.perturb (h : Model x a p) :
    ContDiffAt ℝ 2 (shiftedTilt x a) (p,0) ∧
    ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ b, moments x a (v.1,b) = v.2 → shiftedTilt x a v = b := by
  obtain ⟨d,hd,rank⟩ := h.feasible
  have sm := (shiftedSmooth x a).contDiffAt (x := ((p,0),d))
  have inv := rank
  rw [← shiftedGram] at inv
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let B := sm.implicitFunction nz inv
  have db : ContDiffAt ℝ 2 B (p,0) := sm.contDiffAt_implicitFunction nz inv
  have beq : B (p,0) = d := sm.implicitFunction_apply_self nz inv
  have gc : ContinuousAt (fun v : Offset I J => gram x (controlMass x a v.1 (B v))) (p,0) := by
    have gramSm : ContDiffAt ℝ 1 (fun v : Offset I J => gram x (controlMass x a v.1 (B v))) (p,0) :=
      ContDiffAt.sum fun i _ => (((((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).comp
        (p,(0:J → ℝ)) contDiffAt_fst).mul contDiffAt_const).mul
        ((oddsSmooth x i).contDiffAt.comp (p,0) (db.of_le (by decide))))).smul contDiffAt_const
    exact gramSm.continuousAt
  have full : (gram x (controlMass x a p (B (p,0)))).IsInvertible := by rwa [beq]
  have pos : ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ i, 0 < v.1 i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (h.positive i))
  have near : ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), shiftedTilt x a v = B v ∧
      ∀ b, moments x a (v.1,b) = v.2 → shiftedTilt x a v = b := by
    filter_upwards [pos,sm.eventually_apply_implicitFunction nz inv,
      gc.eventually full.eventually_nhds] with v hp eq hg
    simp only [shiftedMoments,hd,sub_zero,sub_eq_zero] at eq
    have uniq (b) (hb : moments x a (v.1,b) = v.2) : b = B v :=
      momentsInjective hp h.binary hg (hb.trans eq.symm)
    have ex : ∃ b, moments x a (v.1,b) = v.2 := ⟨_,eq⟩
    rw [shiftedTilt,dite_eq_left ex,uniq _ ex.choose_spec]
    exact ⟨rfl,fun b hb => (uniq b hb).symm⟩
  exact ⟨db.congr_of_eventuallyEq (near.mono fun _ r => r.1),near.mono fun _ r => r.2⟩

def atTilt (x : I → J → ℝ) (a y q : I → ℝ) (b : J → ℝ) :=
  average x a y (fun _ => b) id q

def adjusted (x : I → J → ℝ) (a y : I → ℝ) (v : Offset I J) :=
  atTilt x a y v.1 (shiftedTilt x a v)

theorem adjustedZero (x : I → J → ℝ) (a y q : I → ℝ) :
    adjusted x a y (q,0) = effect x a y q := by
  unfold effect adjusted atTilt average gap m IPWRA.prediction IPWRA.fit
  simp only [controlWeight,tiltZero]

theorem smoothPrediction (y : I → ℝ) {u : Offset I J → I → ℝ}
    (sm : ∀ i, ContDiffAt ℝ 2 (fun v => u v i) (p,0))
    (rank : (gram x (u (p,0))).IsInvertible) (i : I) :
    ContDiffAt ℝ 2 (fun v => predictor x ((gram x (u v)).inverse (rhs x y (u v))) i) (p,0) := by
  have sg : ContDiffAt ℝ 2 (fun v => gram x (u v)) (p,0) :=
    ContDiffAt.sum fun j _ => (sm j).smul contDiffAt_const
  have sr : ContDiffAt ℝ 2 (fun v => rhs x y (u v)) (p,0) :=
    contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul ((sm j).mul contDiffAt_const)
  have fit := (rank.contDiffAt_map_inverse.comp (f := fun v => gram x (u v)) (p,0) sg).clm_apply sr
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp fit j).mul contDiffAt_const

theorem Model.predictions (h : Model x a p) (y : I → ℝ) (i : I) :
    ContDiffAt ℝ 2 (fun v : Offset I J => m x a y 0 v.1 i) (p,0) ∧
    ContDiffAt ℝ 2 (fun v : Offset I J => m x (1-a) y (fun _ => shiftedTilt x a v) v.1 i) (p,0) := by
  constructor
  · apply smoothPrediction (u := fun v => IPWRA.weight (divisor x 0) a v.1) y _ h.treated.full
    intro j
    simp only [weightEq,zeroWeight]
    fun_prop
  · unfold m IPWRA.prediction IPWRA.fit
    simp only [controlWeight]
    apply smoothPrediction (u := fun v => controlMass x a v.1 (shiftedTilt x a v)) y _
      h.localFit.2.self_of_nhds.2
    intro j
    have exp : ContDiff ℝ 2 (fun b => odds x b j) := by unfold odds predictor; fun_prop
    have q : ContDiffAt ℝ 2 (fun v : Offset I J => v.1 j) (p,0) := by fun_prop
    exact (q.mul contDiffAt_const).mul (exp.contDiffAt.comp (p,0) h.perturb.1)

theorem Model.smoothAdjusted (h : Model x a p) (y : I → ℝ) :
    ContDiffAt ℝ 2 (adjusted x a y) (p,0) := by
  have mass (i) : ContDiffAt ℝ 2 (fun v : Offset I J => treatedMass a v.1 i) (p,0) := by
    unfold treatedMass
    fun_prop
  exact (ContDiffAt.sum fun i _ => (mass i).mul ((h.predictions y i).1.sub
    (h.predictions y i).2)).fun_div (ContDiffAt.sum fun i _ => mass i) h.mass.ne'

end
end CausalEconometrics.Entropy
