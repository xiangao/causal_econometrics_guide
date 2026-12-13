import ProfileInference.EntropyIntervals

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Regression
open IPWRA (gram rhs)
open ProfileInference (predictor)
noncomputable section

abbrev Fit (J : Type*) := (J → ℝ) × (J → ℝ) × (J → ℝ)
abbrev Input (I J : Type*) := (I → ℝ) × Fit J
abbrev Rule (I J : Type*) := ℕ → (I → ℝ) → Fit J

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p : I → ℝ}

def targetMean (x : I → J → ℝ) (a q : I → ℝ) (c : Fit J) :=
  (∑ i, treatedMass a q i * (predictor x c.2.1 i - predictor x c.2.2 i)) / share a q

def normal (x : I → J → ℝ) (y u : I → ℝ) (d : J → ℝ) := gram x u d - rhs x y u

def errors (x : I → J → ℝ) (a y q : I → ℝ) (c : Fit J) : Fit J :=
  (moments x a (q,c.1),normal x y (treatedMass a q) c.2.1,
    normal x y (controlMass x a q c.1) c.2.2)

def solve (x : I → J → ℝ) (y u : I → ℝ) (r : J → ℝ) :=
  (gram x u).inverse (rhs x y u + r)

def rootFit (x : I → J → ℝ) (a y q : I → ℝ) : Fit J :=
  (tilt x a q,IPWRA.fit (divisor x 0) x a y q,IPWRA.fit (divisor x (tilt x a)) x (1-a) y q)

def recover (x : I → J → ℝ) (a y : I → ℝ) (v : Input I J) : Fit J :=
  let b := shiftedTilt x a (v.1,v.2.1)
  (b,solve x y (treatedMass a v.1) v.2.2.1,solve x y (controlMass x a v.1 b) v.2.2.2)

def surface (x : I → J → ℝ) (a y : I → ℝ) (v : Input I J) :=
  targetMean x a v.1 (recover x a y v)

omit [Fintype I] in
theorem treatedWeight (x : I → J → ℝ) (a q : I → ℝ) :
    IPWRA.weight (divisor x 0) a q = treatedMass a q := by
  funext i
  rw [weightEq,zeroWeight]
  rfl

theorem recoverZero (x : I → J → ℝ) (a y q : I → ℝ) :
    recover x a y (q,0) = rootFit x a y q := by
  simp only [recover,rootFit,Prod.fst_zero,Prod.snd_zero,tiltZero,solve,add_zero,
    IPWRA.fit,treatedWeight,controlWeight]

theorem valueAtBalance (x : I → J → ℝ) (a y q : I → ℝ) (r : J → ℝ) :
    surface x a y (q,r,0,0) = adjusted x a y (q,r) := by
  simp only [surface,targetMean,recover,solve,add_zero,adjusted,atTilt,average,gap,m,
    IPWRA.prediction,IPWRA.fit,treatedWeight,controlWeight,id_eq]

theorem solveNormal {u : I → ℝ} (rank : (gram x u).IsInvertible) (y : I → ℝ) (d : J → ℝ) :
    solve x y u (normal x y u d) = d := by
  rw [solve,rank.inverse_apply_eq,normal,add_sub_cancel]

theorem smoothSolve (y : I → ℝ) {u : Input I J → I → ℝ} {r : Input I J → J → ℝ}
    (sm : ∀ i, ContDiffAt ℝ 1 (fun v => u v i) (p,0))
    (sr : ContDiffAt ℝ 1 r (p,0)) (rank : (gram x (u (p,0))).IsInvertible) :
    ContDiffAt ℝ 1 (fun v => solve x y (u v) (r v)) (p,0) ∧
    ∀ᶠ v in 𝓝 (p,(0 : Fit J)), (gram x (u v)).IsInvertible := by
  have sg : ContDiffAt ℝ 1 (fun v => gram x (u v)) (p,0) :=
    ContDiffAt.sum fun j _ => (sm j).smul contDiffAt_const
  have sy : ContDiffAt ℝ 1 (fun v => rhs x y (u v)) (p,0) :=
    contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul ((sm j).mul contDiffAt_const)
  exact ⟨(rank.contDiffAt_map_inverse.comp (f := fun v => gram x (u v)) (p,0) sg).clm_apply
    (sy.add sr),sg.continuousAt.eventually rank.eventually_nhds⟩

theorem properties (h : Model x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (recover x a y) (p,0) ∧ ContDiffAt ℝ 1 (surface x a y) (p,0) ∧
      ∀ᶠ v in 𝓝 (p,(0 : Fit J)), ∀ c, errors x a y v.1 c = v.2 → recover x a y v = c := by
  let Z := fun v : Input I J => (v.1,v.2.1)
  let B := shiftedTilt x a ∘ Z
  have sz : ContDiffAt ℝ 1 Z (p,0) := by unfold Z; fun_prop
  have sb : ContDiffAt ℝ 1 B (p,0) :=
    (h.perturb.1.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).comp (f := Z) (p,0) sz
  have st (i) : ContDiffAt ℝ 1 (fun v : Input I J => treatedMass a v.1 i) (p,0) := by
    unfold treatedMass
    fun_prop
  have sc (i) : ContDiffAt ℝ 1 (fun v : Input I J => controlMass x a v.1 (B v) i) (p,0) := by
    have q : ContDiffAt ℝ 1 (fun v : Input I J => v.1 i) (p,0) := by fun_prop
    exact (q.mul contDiffAt_const).mul ((oddsSmooth x i).contDiffAt.comp (p,0) sb)
  obtain ⟨ft,rt⟩ := smoothSolve (u := fun v => treatedMass a v.1) (r := fun v => v.2.2.1)
    y st (by fun_prop) h.first
  obtain ⟨fc,rc⟩ := smoothSolve (u := fun v => controlMass x a v.1 (B v)) (r := fun v => v.2.2.2)
    y sc (by fun_prop) h.localFit.2.self_of_nhds.2
  refine ⟨sb.prodMk (ft.prodMk fc),?_,?_⟩
  · exact (ContDiffAt.sum fun i _ => (st i).mul
      ((ContDiffAt.sum fun j _ => (contDiffAt_pi.mp ft j).mul contDiffAt_const).sub
       (ContDiffAt.sum fun j _ => (contDiffAt_pi.mp fc j).mul contDiffAt_const))).fun_div
         (ContDiffAt.sum fun i _ => st i) h.mass.ne'
  filter_upwards [rt,rc,sz.continuousAt.eventually h.perturb.2] with v ht hc eq
  intro c he
  have eb : B v = c.1 := eq _ (congrArg Prod.fst he)
  rw [eb] at hc
  change shiftedTilt x a (v.1,v.2.1) = c.1 at eb
  unfold recover
  dsimp only
  rw [eb,← show normal x y (treatedMass a v.1) c.2.1 = v.2.2.1 from
    congrArg (fun e : Fit J => e.2.1) he,← show normal x y (controlMass x a v.1 c.1) c.2.2 =
      v.2.2.2 from congrArg (fun e : Fit J => e.2.2) he,solveNormal ht,solveNormal hc]

def size (e : Fit J) := ‖e.1‖^2 + ‖e.2‖

/-- The regression errors enter to first order and the balance error
enters to second order, uniformly over nearby tables. -/
theorem errorBound (h : Model x a p) (y : I → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (p,(0 : Fit J)), ∀ c, errors x a y v.1 c = v.2 →
      ‖targetMean x a v.1 c - effect x a y v.1‖ ≤ C * size v.2 := by
  obtain ⟨_,sm,inv⟩ := properties h y
  obtain ⟨L,s,hs,lip⟩ := sm.exists_lipschitzOnWith
  obtain ⟨K,nk,quad⟩ := h.balanceBound y
  have m : Tendsto (fun v : Input I J => (v.1,v.2.1)) (𝓝 (p,0)) (𝓝 (p,0)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  have z : Tendsto (fun v : Input I J => (v.1,v.2.1,(0:J → ℝ),(0:J → ℝ)))
      (𝓝 (p,0)) (𝓝 (p,0)) := continuousAt_fst.prodMk_nhds
        (continuousAt_snd.fst.prodMk_nhds tendsto_const_nhds)
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [hs,z.eventually hs,inv,m.eventually quad] with v hv hz hi hq
  intro c he
  have l := lip.norm_sub_le hv hz
  have norm : ‖v - (v.1,v.2.1,0,0)‖ = ‖v.2.2‖ := by
    simp [Prod.norm_def]
  rw [norm,valueAtBalance] at l
  have b := hq c.1 (congrArg Prod.fst he)
  have t : shiftedTilt x a (v.1,v.2.1) = c.1 := congrArg Prod.fst (hi c he)
  rw [adjusted,t] at l
  rw [← hi c he]
  change ‖surface x a y v - _‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (atTilt x a y v.1 c.1) _).trans ?_
  apply (add_le_add l b).trans
  unfold size
  nlinarith [mul_nonneg nk (norm_nonneg v.2.2),mul_nonneg L.coe_nonneg (sq_nonneg ‖v.2.1‖)]

end
end CausalEconometrics.Entropy.Joint
