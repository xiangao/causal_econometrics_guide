import ProfileInference.StackedFit

open Filter
open scoped Topology
namespace CausalEconometrics.Stacked
open Regression
open IPWRA (gram rhs)
open ProfileInference (prob)
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ} {w : Bool}

def equations (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (v : Input I J K) : Input I J K :=
  (v.1,residual w z x a y v.1 v.2)

def value (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (v : Input I J K) := estimate w z x a y v.1 v.2

theorem normalSmooth (w : Bool) (x : I → K → ℝ) (a y : I → ℝ)
    {e : Input I J K → I → ℝ} {c : Input I J K → K → ℝ}
    (sm : ∀ i, ContDiff ℝ 1 (fun v => e v i)) (pos : ∀ v i, 0 < e v i)
    (sc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (fun v => normal w x v.1 a y (e v) (c v)) := by
  let W := fun v : Input I J K => weights w v.1 a (e v)
  have sw (i) : ContDiff ℝ 1 (fun v => W v i) := by
    have q : ContDiff ℝ 1 (fun v : Input I J K => v.1 i) := by fun_prop
    have num := q.mul (contDiff_const (c := a i))
    unfold W weights
    split
    · exact num.fun_div (sm i) (fun v => (pos v i).ne')
    · exact num.fun_div contDiff_const (fun _ => one_ne_zero)
  have sg : ContDiff ℝ 1 (fun v => gram x (W v)) :=
    ContDiff.sum fun i _ => (sw i).smul contDiff_const
  have right : ContDiff ℝ 1 (fun v => rhs x y (W v)) :=
    contDiff_pi.mpr fun _ => ContDiff.sum fun i _ =>
      contDiff_const.mul ((sw i).mul contDiff_const)
  exact (sg.clm_apply sc).sub right

theorem equationsSmooth (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) :
    ContDiff ℝ 1 (equations w z x a y) := by
  let e := fun v : Input I J K => prob z v.2.1
  have sm (i) : ContDiff ℝ 1 (fun v => e v i) :=
    (probSmooth z i).comp (contDiff_fst.comp contDiff_snd)
  have ht := normalSmooth w x a y (c := fun v => v.2.2.1)
    sm (fun _ _ => Real.sigmoid_pos _) (by fun_prop)
  have hc := normalSmooth w x (1-a) y (c := fun v => v.2.2.2) (e := fun v => 1 - e v)
    (fun i => contDiff_const.sub (sm i)) (fun _ _ => sub_pos.mpr (Real.sigmoid_lt_one _))
    (by fun_prop)
  have sc : ContDiff ℝ 1 (fun v : Input I J K => score z a (v.1,v.2.1)) :=
    (scoreSmooth z a).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact contDiff_fst.prodMk (sc.prodMk (ht.prodMk hc))

/-- Compute the influence derivative at the returned coefficients by
solving a linear system. No shifted fits are needed for this formula. -/
def linearization (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (v : Input I J K) :=
  (fderiv ℝ (value w z x a y) v).comp (fderiv ℝ (equations w z x a y) v).inverse

theorem Regular.jacobian (h : Regular w z x a p) (y : I → ℝ) :
    ∀ᶠ u in 𝓝 (p,(0 : Coefs J K)), ∀ v, equations w z x a y v = u →
      (fderiv ℝ (equations w z x a y) v).IsInvertible ∧
      linearization w z x a y v = fderiv ℝ (surface w z x a y) u := by
  let L := equations w z x a y
  let B := recover w z x a y
  let F := surface w z x a y
  let T := value w z x a y
  obtain ⟨sm,sb,props⟩ := h.properties y
  filter_upwards [eventually_eventually_nhds.mpr props,sm.eventually (by simp),
    sb.eventually (by simp)] with u near fu bu
  intro v hv
  have dl := ((equationsSmooth w z x a y).differentiable one_ne_zero v)
  have db : DifferentiableAt ℝ B (L v) := by rw [show L v = u from hv]; exact (bu.differentiableAt one_ne_zero)
  have df : DifferentiableAt ℝ F (L v) := by rw [show L v = u from hv]; exact (fu.differentiableAt one_ne_zero)
  have localEq : B ∘ L =ᶠ[𝓝 v] id := by
    have tend : Tendsto L (𝓝 v) (𝓝 u) := hv ▸ dl.continuousAt
    filter_upwards [tend.eventually near] with t ht
    exact ht.2 t.2 rfl
  have ident := (db.hasFDerivAt.comp v dl.hasFDerivAt).congr_of_eventuallyEq localEq.symm
  have left := ident.unique (hasFDerivAt_id v)
  let A := fderiv ℝ L v
  have inj : Function.Injective A.toLinearMap := by
    have eq (s : Input I J K) : fderiv ℝ B (L v) (A s) = s :=
      DFunLike.congr_fun left s
    intro s t same
    exact (eq s).symm.trans ((congrArg (fderiv ℝ B (L v)) same).trans (eq t))
  have sur := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  have inv : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩
  have val : T =ᶠ[𝓝 v] F ∘ L := by
    filter_upwards [localEq] with t ht
    exact (congrArg T (show B (L t) = t from ht)).symm
  have rule := (df.hasFDerivAt.comp v dl.hasFDerivAt).congr_of_eventuallyEq val
  refine ⟨inv,?_⟩
  change (fderiv ℝ T v).comp A.inverse = fderiv ℝ F u
  rw [rule.fderiv,← hv]
  apply ContinuousLinearMap.ext
  intro s
  exact congrArg (fderiv ℝ F (L v)) (inv.self_apply_inverse s)

end
end CausalEconometrics.Stacked
