import ProfileInference.AIPW
import ProfileInference.ScoreResidual

open Filter
open scoped Topology
namespace CausalEconometrics.Stacked
open Regression
open ProfileInference (prob predictor)
open IPWRA (gram rhs)
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ}

abbrev Coefs (J K : Type*) := (J → ℝ) × (K → ℝ) × (K → ℝ)
abbrev Input (I J K : Type*) := (I → ℝ) × Coefs J K

open Classical in
def beta (z : I → J → ℝ) (a : I → ℝ) (v : (I → ℝ) × (J → ℝ)) :=
  if h : ∃ b, score z a (v.1,b) = v.2 then h.choose else 0

theorem betaZero (z : I → J → ℝ) (a q : I → ℝ) :
    beta z a (q,0) = logit z a q := rfl

theorem betaSmooth (h : Logistic z a p) :
    ContDiffAt ℝ 1 (beta z a) (p,0) := by
  obtain ⟨d,hd⟩ := h.root
  have sm := (shiftedSmooth z a).contDiffAt (x := ((p,0),d))
  have inv := informationInvertible h.positive h.rank a d
  rw [← shiftedPartial] at inv
  apply (sm.contDiffAt_implicitFunction one_ne_zero inv).congr_of_eventuallyEq
  have pos : ∀ᶠ v in 𝓝 (p,(0 : J → ℝ)), ∀ i, 0 < v.1 i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (h.positive i))
  filter_upwards [pos,sm.eventually_apply_implicitFunction one_ne_zero inv] with v hp eq
  simp only [shifted,hd,sub_zero,sub_eq_zero] at eq
  have ex : ∃ b, score z a (v.1,b) = v.2 := ⟨_,eq⟩
  rw [beta,dite_eq_left ex]
  exact scoreInjective hp h.rank (ex.choose_spec.trans eq.symm)

/-- With weighting, the regression uses inverse arm probabilities.
Otherwise it uses ordinary least squares and the mean is augmented. -/
def weights (weighted : Bool) (q a e : I → ℝ) (i : I) :=
  q i * a i / (if weighted then e i else 1)

def normal (weighted : Bool) (x : I → K → ℝ) (q a y e : I → ℝ) (c : K → ℝ) :=
  let w := weights weighted q a e
  gram x w c - rhs x y w

def residual (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ)
    (a y q : I → ℝ) (c : Coefs J K) : Coefs J K :=
  let e := prob z c.1
  (score z a (q,c.1),normal weighted x q a y e c.2.1,
    normal weighted x q (1-a) y (1-e) c.2.2)

def armMean (weighted : Bool) (x : I → K → ℝ) (q a y e : I → ℝ) (c : K → ℝ) :=
  ∑ i, q i * (if weighted then predictor x c i else
    predictor x c i + a i / e i * (y i - predictor x c i))

def estimate (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ)
    (a y q : I → ℝ) (c : Coefs J K) :=
  let e := prob z c.1
  armMean weighted x q a y e c.2.1 - armMean weighted x q (1-a) y (1-e) c.2.2

def solve (x : I → K → ℝ) (y w : I → ℝ) (r : K → ℝ) :=
  (gram x w).inverse (rhs x y w + r)

def shiftedMean (weighted : Bool) (x : I → K → ℝ) (q a y e : I → ℝ) (r : K → ℝ) :=
  armMean weighted x q a y e (solve x y (weights weighted q a e) r)

/-- Treat the three score residuals as additional inputs. -/
def surface (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ)
    (a y : I → ℝ) (v : Input I J K) :=
  let e := prob z (beta z a (v.1,v.2.1))
  shiftedMean weighted x v.1 a y e v.2.2.1 -
    shiftedMean weighted x v.1 (1-a) y (1-e) v.2.2.2

def exactEffect (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) :=
  if weighted then IPWRA.effect z x a y else AIPW.effect z x a y

theorem surfaceZero (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y q : I → ℝ) :
    surface weighted z x a y (q,0) = exactEffect weighted z x a y q := by
  cases weighted <;> simp only [surface,shiftedMean,solve,Prod.fst_zero,Prod.snd_zero,
    add_zero,armMean,exactEffect,ite_true,Bool.false_eq_true,ite_false] <;> rfl

variable {w : Bool}

structure Regular (weighted : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a p : I → ℝ) : Prop
    extends Design z a p where
  firstGram : (gram x (weights weighted p a (prob z (logit z a p)))).IsInvertible
  secondGram : (gram x (weights weighted p (1-a) (1-prob z (logit z a p)))).IsInvertible

theorem regularAIPW (h : AIPW.Model z x a p) : Regular false z x a p :=
  ⟨h.toDesign,h.treatedRank,h.controlRank⟩

theorem regularIPWRA (h : IPWRA.Model z x a p) : Regular true z x a p :=
  ⟨h.toDesign,h.treatedRank,h.controlRank⟩

def probabilities (z : I → J → ℝ) (a : I → ℝ) (v : Input I J K) :=
  prob z (beta z a (v.1,v.2.1))

def recover (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (v : Input I J K) : Input I J K :=
  let e := probabilities z a v
  (v.1,beta z a (v.1,v.2.1),solve x y (weights w v.1 a e) v.2.2.1,
    solve x y (weights w v.1 (1-a) (1-e)) v.2.2.2)

theorem armProperties {e : Input I J K → I → ℝ} {r : Input I J K → K → ℝ}
    (y : I → ℝ) (sm : ∀ i, ContDiffAt ℝ 1 (fun v => e v i) (p,0))
    (pos : ∀ i, 0 < e (p,0) i) (sr : ContDiffAt ℝ 1 r (p,0))
    (rank : (gram x (weights w p a (e (p,0)))).IsInvertible) :
    ContDiffAt ℝ 1 (fun v => shiftedMean w x v.1 a y (e v) (r v)) (p,0) ∧
    ContDiffAt ℝ 1 (fun v => solve x y (weights w v.1 a (e v)) (r v)) (p,0) ∧
    ∀ᶠ v in 𝓝 (p,(0 : Coefs J K)), (gram x (weights w v.1 a (e v))).IsInvertible := by
  let W := fun v : Input I J K => weights w v.1 a (e v)
  have sw (i) : ContDiffAt ℝ 1 (fun v => W v i) (p,0) := by
    have q : ContDiffAt ℝ 1 (fun v : Input I J K => v.1 i) (p,0) := by fun_prop
    have num := q.mul (contDiffAt_const (c := a i))
    unfold W weights
    split
    · exact num.fun_div (sm i) (pos i).ne'
    · exact num.fun_div contDiffAt_const one_ne_zero
  have sg : ContDiffAt ℝ 1 (fun v => gram x (W v)) (p,0) :=
    ContDiffAt.sum fun i _ => (sw i).smul contDiffAt_const
  have right : ContDiffAt ℝ 1 (fun v => rhs x y (W v)) (p,0) :=
    contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun i _ =>
      contDiffAt_const.mul ((sw i).mul contDiffAt_const)
  change (gram x (W (p,0))).IsInvertible at rank
  have fit : ContDiffAt ℝ 1 (fun v => solve x y (W v) (r v)) (p,0) :=
    (rank.contDiffAt_map_inverse.comp (f := fun v => gram x (W v)) (p,0) sg).clm_apply (right.add sr)
  refine ⟨?_,fit,sg.continuousAt.eventually rank.eventually_nhds⟩
  apply ContDiffAt.sum
  intro i _
  have m : ContDiffAt ℝ 1 (fun v => predictor x (solve x y (W v) (r v)) i) (p,0) :=
    ContDiffAt.sum fun j _ => (contDiffAt_pi.mp fit j).mul contDiffAt_const
  have q : ContDiffAt ℝ 1 (fun v : Input I J K => v.1 i) (p,0) := by fun_prop
  apply q.mul
  by_cases hw : w = true
  · simp only [ite_eq_left hw]
    exact m
  · simp only [ite_eq_right hw]
    exact m.add (((contDiffAt_const (c := a i)).fun_div (sm i) (pos i).ne').mul ((contDiffAt_const (c := y i)).sub m))

theorem armRecover {q e : I → ℝ} (rank : (gram x (weights w q a e)).IsInvertible)
    (y : I → ℝ) (c : K → ℝ) :
    solve x y (weights w q a e) (normal w x q a y e c) = c := by
  unfold solve
  rw [rank.inverse_apply_eq]
  exact add_sub_cancel _ _

/-- The reported coefficients may be arbitrary. When the observed table
and scores are close to (p,0), the shifted equations reproduce the fit. -/
theorem Regular.properties (h : Regular w z x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (surface w z x a y) (p,0) ∧
    ContDiffAt ℝ 1 (recover w z x a y) (p,0) ∧
    ∀ᶠ v in 𝓝 (p,(0 : Coefs J K)),
      (∀ b, score z a (v.1,b) = v.2.1 →
        (gram x (weights w v.1 a (prob z b))).IsInvertible ∧
        (gram x (weights w v.1 (1-a) (1-prob z b))).IsInvertible) ∧
      ∀ c, residual w z x a y v.1 c = v.2 →
        recover w z x a y v = (v.1,c) := by
  let e : Input I J K → I → ℝ := probabilities z a
  have s : ContDiffAt ℝ 1 (fun v : Input I J K => (v.1,v.2.1)) (p,0) := by fun_prop
  have sb : ContDiffAt ℝ 1 (fun v : Input I J K => beta z a (v.1,v.2.1)) (p,0) :=
    (betaSmooth h.toLogistic).comp (f := fun v : Input I J K => (v.1,v.2.1)) (p,0) s
  have sm (i) : ContDiffAt ℝ 1 (fun v => e v i) (p,0) :=
    (probSmooth z i).contDiffAt.comp (p,0) sb
  obtain ⟨first,t₁,g₁⟩ := armProperties (e := e) (r := fun v => v.2.2.1) y sm
    (fun _ => Real.sigmoid_pos _) (by fun_prop) h.firstGram
  obtain ⟨second,t₀,g₀⟩ := armProperties (e := fun v => 1 - e v) (r := fun v => v.2.2.2) y
    (fun i => contDiffAt_const.sub (sm i)) (fun _ => sub_pos.mpr (Real.sigmoid_lt_one _))
    (by fun_prop) h.secondGram
  refine ⟨first.sub second,contDiffAt_fst.prodMk (sb.prodMk (t₁.prodMk t₀)),?_⟩
  have pos : ∀ᶠ v in 𝓝 (p,(0 : Coefs J K)), ∀ i, 0 < v.1 i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (h.positive i))
  filter_upwards [pos,g₁,g₀] with v hp ht hc
  have fit (b) (sc : score z a (v.1,b) = v.2.1) : beta z a (v.1,v.2.1) = b := by
    have ex : ∃ d, score z a (v.1,d) = v.2.1 := ⟨_,sc⟩
    rw [beta,dite_eq_left ex,scoreInjective hp h.rank (ex.choose_spec.trans sc.symm)]
  constructor
  · intro b sc
    rw [← fit b sc]
    exact ⟨ht,hc⟩
  intro c hc'
  have sc : score z a (v.1,c.1) = v.2.1 := congrArg Prod.fst hc'
  have eq : e v = prob z c.1 := congrArg (prob z) (fit _ sc)
  rw [eq] at ht hc
  unfold recover
  rw [fit _ sc,show probabilities z a v = _ from eq,← hc']
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (armRecover ht y c.2.1) (armRecover hc y c.2.2)))

theorem valueRecover (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ)
    (v : Input I J K) :
    surface w z x a y v = estimate w z x a y v.1 (recover w z x a y v).2 := rfl

end
end CausalEconometrics.Stacked
