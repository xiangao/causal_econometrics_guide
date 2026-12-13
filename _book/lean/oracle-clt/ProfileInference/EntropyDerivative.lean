import ProfileInference.EntropyFit

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
open IPWRA (gram weight pairing)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {a p y u : I → ℝ} {B : (I → ℝ) → J → ℝ}

def divisor (x : I → J → ℝ) (B : (I → ℝ) → J → ℝ) (i : I) (q : I → ℝ) :=
  (odds x (B q) i)⁻¹

def m (x : I → J → ℝ) (a y : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) :=
  IPWRA.prediction (divisor x B) x a y q

def w (x : I → J → ℝ) (a : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) (i : I) :=
  a i * odds x (B q) i

def row (x : I → J → ℝ) (a y : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) (i : I) :=
  w x a B q i * (y i - m x a y B q i)

omit [Fintype I] in
theorem weightEq (x : I → J → ℝ) (a : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) (i : I) :
    weight (divisor x B) a q i = q i * w x a B q i := by
  simp [weight,divisor,w,mul_assoc]

omit [Fintype I] in
theorem zeroWeight (x : I → J → ℝ) (a q : I → ℝ) (i : I) : w x a 0 q i = a i := by
  simp [w,odds,predictor]

omit [Fintype I] in
theorem controlWeight (x : I → J → ℝ) (a q : I → ℝ) (B : (I → ℝ) → J → ℝ) :
    weight (divisor x B) (1-a) q = controlMass x a q (B q) := by
  funext i
  rw [weightEq]
  simp [w,controlMass,mul_assoc]

structure Arm (x : I → J → ℝ) (a p : I → ℝ) (B : (I → ℝ) → J → ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 B p
  intercept : IPWRA.Includes x 1
  full : (gram x (weight (divisor x B) a p)).IsInvertible

theorem Arm.fit (h : Arm x a p B) : IPWRA.Arm (divisor x B) x a p := by
  have pos (i) : 0 < odds x (B p) i := Real.exp_pos _
  exact ⟨fun i => ((oddsSmooth x i).contDiffAt.comp p h.smooth).inv (pos i).ne',
    fun i => inv_ne_zero (pos i).ne',h.full⟩

theorem Model.treated (h : Model x a p) : Arm x a p 0 := by
  have eq : weight (divisor x 0) a p = treatedMass a p := by
    funext i
    rw [weightEq,zeroWeight]
    rfl
  exact ⟨contDiffAt_const,h.intercept,by rw [eq]; exact h.first⟩

theorem Model.controls (h : Model x a p) (sm : ContDiffAt ℝ 1 B p) (same : B p = tilt x a p) :
    Arm x (1-a) p B := by
  refine ⟨sm,h.intercept,?_⟩
  rw [controlWeight,same]
  exact h.localFit.2.self_of_nhds.2

theorem Model.balance (h : Model x a p) (same : B p = tilt x a p) :
    columns x (weight (divisor x B) (1-a) p) = columns x (treatedMass a p) := by
  rw [controlWeight,same,← sub_eq_zero]
  refine Eq.trans ?_ h.localFit.2.self_of_nhds.1
  funext j
  simp only [moments,columns,controlMass,treatedMass,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Arm.center (h : Arm x a p B) (y : I → ℝ) :
    ∀ᶠ q in 𝓝 p, ∑ i, q i * row x a y B q i = 0 := by
  obtain ⟨b,hb⟩ := h.intercept
  filter_upwards [h.fit.normal y] with q hq
  simpa only [hb,Pi.one_apply,one_mul,weightEq,mul_assoc,row,m,IPWRA.prediction] using
    orthogonal hq b

theorem Arm.smoothM (h : Arm x a p B) (y : I → ℝ) (i : I) :
    ContDiffAt ℝ 1 (fun q => m x a y B q i) p :=
  ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (h.fit.smoothFit y) j).mul contDiffAt_const

/-- The change in log weights lies in the span of the outcome regressors.
Its pairing with the weighted residuals therefore vanishes. -/
theorem Arm.change (h : Arm x a p B) (y v : I → ℝ) :
    ∑ i, weight (divisor x B) a p i *
      predictor x (fderiv ℝ (IPWRA.fit (divisor x B) x a y) p v) i =
      ∑ i, v i * row x a y B p i := by
  let d := fderiv ℝ B p v
  let g := fderiv ℝ (IPWRA.fit (divisor x B) x a y) p v
  let f := fun t => ∑ i, line p v t i * row x a y B (line p v t) i
  have df : HasDerivAt f (∑ i, (v i * row x a y B p i +
      p i * (a i * (odds x (B p) i * predictor x d i) * (y i - m x a y B p i) +
        w x a B p i * (-predictor x g i)))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have dx : HasDerivAt (fun t => predictor x (B (line p v t)) i) (predictor x d i) 0 :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp (direction h.smooth v) j).mul_const _
    have hi := (hasDerivAt_pi.mp (lineDeriv p v) i).fun_mul
      ((dx.exp.const_mul (a i)).fun_mul ((h.fit.dPrediction y v i).const_sub (y i)))
    rw [atZero] at hi
    exact hi
  have eq : f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    have path := (lineDeriv p v).continuousAt.tendsto
    rw [atZero] at path
    exact path.eventually (h.center y)
  have zero := df.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq eq)
  have ort := orthogonal (h.fit.normal y).self_of_nhds d
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.mpr (ort.trans zero.symm))
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightEq,row,w,m,IPWRA.prediction,g]
  ring

def gap (x : I → J → ℝ) (a y : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) (i : I) :=
  m x a y 0 q i - m x (1-a) y B q i

def average (x : I → J → ℝ) (a y : I → ℝ) (B : (I → ℝ) → J → ℝ)
    (Q : (I → ℝ) → I → ℝ) (q : I → ℝ) :=
  (∑ i, treatedMass a (Q q) i * gap x a y B q i) / share a (Q q)

def effect (x : I → J → ℝ) (a y : I → ℝ) := average x a y (tilt x a) id

def regression (x : I → J → ℝ) (a y : I → ℝ) (B : (I → ℝ) → J → ℝ) (q : I → ℝ) (i : I) :=
  row x a y 0 q i - row x (1-a) y B q i

def composition (x : I → J → ℝ) (a y p : I → ℝ) (i : I) :=
  a i * (gap x a y (tilt x a) p i - effect x a y p)

theorem Model.smoothEffect (h : Model x a p) (y : I → ℝ) : ContDiffAt ℝ 1 (effect x a y) p := by
  have mass (i) : ContDiffAt ℝ 1 (fun q => treatedMass a q i) p :=
    (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const
  exact (ContDiffAt.sum fun i _ => (mass i).mul ((h.treated.smoothM y i).sub
    ((h.controls h.localFit.1 rfl).smoothM y i))).fun_div
      (ContDiffAt.sum fun i _ => mass i) h.mass.ne'

theorem Model.near (h : Model x a p) : ∀ᶠ q in 𝓝 p, Model x a q := by
  have pos : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.positive i))
  have mass : Continuous (share a) := by unfold share treatedMass; fun_prop
  have gramSm : ContDiffAt ℝ 1 (fun q => gram x (treatedMass a q)) p :=
    ContDiffAt.sum fun i _ => ((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul
      contDiffAt_const).smul contDiffAt_const
  filter_upwards [pos,mass.continuousAt.eventually (lt_mem_nhds h.mass),
    gramSm.continuousAt.eventually h.first.eventually_nhds,h.localFit.2] with q hq hm hg hf
  exact ⟨hq,h.binary,h.intercept,hm,hg,_,hf⟩

theorem Model.averageChange (h : Model x a p) (y v : I → ℝ)
    (sm : ContDiffAt ℝ 1 B p) (same : B p = tilt x a p)
    {Q : (I → ℝ) → I → ℝ} {d : I → ℝ} (base : Q p = p)
    (path : HasDerivAt (fun t => Q (line p v t)) d 0) :
    HasDerivAt (fun t => average x a y B Q (line p v t))
      (((∑ i, v i * regression x a y (tilt x a) p i) +
        ∑ i, d i * composition x a y p i) / share a p) 0 := by
  let R := fun i => gap x a y B p i
  let b₁ := fderiv ℝ (IPWRA.fit (divisor x 0) x a y) p v
  let b₀ := fderiv ℝ (IPWRA.fit (divisor x B) x (1-a) y) p v
  let U := fun i => predictor x b₁ i - predictor x b₀ i
  have c := h.controls sm same
  have change : ∑ i, treatedMass a p i * U i = ∑ i, v i * regression x a y B p i := by
    have t := h.treated.change y v
    simp only [weightEq,zeroWeight] at t
    have f : ∑ i, treatedMass a p i * predictor x b₀ i =
        ∑ i, v i * row x (1-a) y B p i := by
      rw [pairing,← h.balance same,← pairing]
      exact c.change y v
    simp only [U,regression,mul_sub,Finset.sum_sub_distrib,f]
    exact congrArg (· - _) t
  let num := fun t => ∑ i, treatedMass a (Q (line p v t)) i * gap x a y B (line p v t) i
  have ds (i) : HasDerivAt (fun t => treatedMass a (Q (line p v t)) i) (d i * a i) 0 :=
    (hasDerivAt_pi.mp path i).mul_const _
  have dn : HasDerivAt num (∑ i, (d i * a i * R i + treatedMass a p i * U i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi := (ds i).fun_mul ((h.treated.fit.dPrediction y v i).sub (c.fit.dPrediction y v i))
    simp only [Pi.sub_apply,atZero,base] at hi
    exact hi
  have dd : HasDerivAt (fun t => share a (Q (line p v t))) (∑ i, d i * a i) 0 :=
    HasDerivAt.fun_sum fun i _ => ds i
  have deriv := dn.fun_div dd (by rw [atZero,base]; exact h.mass.ne')
  have cm : m x (1-a) y B p = m x (1-a) y (tilt x a) p := by
    unfold m IPWRA.prediction IPWRA.fit
    rw [controlWeight,controlWeight,same]
  have gr : R = gap x a y (tilt x a) p := by
    funext i
    simp only [R,gap,cm]
  have reg : regression x a y B p = regression x a y (tilt x a) p := by
    funext i
    simp only [regression,row,cm,w,same]
  rw [Finset.sum_add_distrib,change,reg,gr] at deriv
  have num0 : num 0 = effect x a y p * share a p := by
    unfold num
    rw [atZero,base]
    change (∑ i, treatedMass a p i * R i) = _
    rw [gr,effect,average,id_eq,div_mul_cancel₀ _ h.mass.ne']
  rw [num0,atZero,base] at deriv
  convert! deriv using 1
  simp only [composition,← mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  field_simp [h.mass.ne']
  ring

end
end CausalEconometrics.Entropy
