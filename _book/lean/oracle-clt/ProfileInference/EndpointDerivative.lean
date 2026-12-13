import ProfileInference.Regression

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {p a y : I → ℝ} {z : I → J → ℝ} {x : I → K → ℝ} {L : ℝ}

def line (p v : I → ℝ) (t : ℝ) := p + t • v

omit [Fintype I] in
theorem atZero (p v : I → ℝ) : line p v 0 = p := by simp [line]

theorem lineDeriv (p v : I → ℝ) : HasDerivAt (line p v) v 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

theorem direction {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : (I → ℝ) → M} (h : ContDiffAt ℝ 1 F p) (v : I → ℝ) :
    HasDerivAt (fun t => F (line p v t)) (fderiv ℝ F p v) 0 :=
  (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (lineDeriv p v) (atZero p v).symm

def shift (z : I → J → ℝ) (a p v : I → ℝ) (i : I) :=
  predictor z (fderiv ℝ (logit z a) p v) i

theorem Logistic.change (h : Logistic z a p) (v : I → ℝ) (i : I) :
    HasDerivAt (fun t => fittedProb z a i (line p v t))
      (fittedProb z a i p * (1 - fittedProb z a i p) * shift z a p v i) 0 := by
  have dl : HasDerivAt (fun t => predictor z (logit z a (line p v t)) i)
      (shift z a p v i) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_pi.mp (direction h.smooth v) j).mul_const _
  exact (Real.hasDerivAt_sigmoid _).comp_of_eq 0 dl (by rw [atZero])

/-- The derivative of the fitted logit solves the information equations.
The right side is the change in the empirical score at fixed coefficients. -/
theorem Logistic.equations (h : Logistic z a p) (v : I → ℝ) :
    partialScore z a p (logit z a p) (fderiv ℝ (logit z a) p v) =
      columns z (fun i => v i * (a i - fittedProb z a i p)) := by
  rw [information]
  funext j
  let m := fun i => fittedProb z a i p
  let d := fun i => m i * (1-m i) * shift z a p v i
  let f := fun t => score z a (line p v t,logit z a (line p v t)) j
  have df : HasDerivAt f
      (∑ i, z i j * (v i * (m i-a i) + p i * d i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi := ((hasDerivAt_pi.mp (lineDeriv p v) i).fun_mul
      ((h.change v i).sub_const (a i))).const_mul (z i j)
    rw [atZero] at hi
    exact hi
  have eq : f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    have lim := (lineDeriv p v).continuousAt.tendsto
    rw [atZero] at lim
    filter_upwards [lim.eventually h.localFit.2] with t ht
    exact congrFun ht j
  have zero := df.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq eq)
  change ∑ i, z i j * (p i * d i) = ∑ i, z i j * (v i * (a i-m i))
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,← zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

def row (r e a y k B : ℝ) := r * a * ((y-B)/e + odds e * k)

def rowChange (r v e d a y k B : ℝ) :=
  v * a * ((y-B)/e + odds e * k) - r * a * odds e * (y+k-B) * d

theorem rowDeriv {r e : ℝ → ℝ} {v d : ℝ} (a y k B : ℝ)
    (dr : HasDerivAt r v 0) (de : HasDerivAt e (e 0 * (1-e 0) * d) 0) (pos : 0 < e 0) :
    HasDerivAt (fun t => row (r t) (e t) a y k B)
      (rowChange (r 0) v (e 0) d a y k B) 0 := by
  have hd := (dr.mul_const a).fun_mul (((hasDerivAt_const (0:ℝ) (y-B)).fun_div de pos.ne').add
    (((de.const_sub 1).fun_div de pos.ne').mul_const k))
  convert! hd using 1
  simp only [rowChange,odds,Pi.add_apply]
  field_simp
  ring

def extra (x : I → K → ℝ) (y : I → ℝ) (L : ℝ) (b : K → ℝ) (i : I) :=
  (L-1/L) * loss (level L) (y i) (predictor x b i)

variable {e : I → (I → ℝ) → ℝ} {b : K → ℝ} {g : I → ℝ} {R : (K → ℝ) →L[ℝ] (I → ℝ)}

theorem ArmLaw.rowIdentity (h : ArmLaw e a p)
    (ok : L = 1 ∨ Interior x y (level L) (weights e a p) b g R) (B : ℝ) :
    ∀ᶠ r in 𝓝 p, denom e a r * (armValue e x a y L r - B) =
      ∑ i, row (r i) (e i r) (a i) (y i) (extra x y L b i) B := by
  have loc : ∀ᶠ r in 𝓝 p, (L-1/L) * minimum x y (level L) (weights e a r) =
      (L-1/L) * objective x y (level L) (weights e a r) b := by
    rcases ok with eq|cert
    · simp [eq]
    have cont : ContinuousAt (weights e a) p :=
      (contDiffAt_pi.mpr h.weightSmooth : ContDiffAt ℝ 1 (weights e a) p).continuousAt
    filter_upwards [cont.eventually cert.stable,h.nonnegative] with r hr nn
    rw [hr nn]
  filter_upwards [loc,h.denomSmooth.continuousAt.eventually (lt_mem_nhds h.denomPos)] with r hr hd
  change 0 < denom e a r at hd
  rw [armValue,mul_sub,mul_div_cancel₀ _ hd.ne',hr,denom,base,objective,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold row weights extra
  ring

/-- First-order change of the normalized endpoint. d is the change
in the fitted log odds for the arm being evaluated. -/
theorem ArmLaw.derivative (h : ArmLaw e a p) (v d : I → ℝ)
    (de : ∀ i, HasDerivAt (fun t => e i (line p v t)) (e i p * (1-e i p) * d i) 0)
    (ok : L = 1 ∨ Interior x y (level L) (weights e a p) b g R) :
    fderiv ℝ (armValue e x a y L) p v =
      (∑ i, rowChange (p i) (v i) (e i p) (d i) (a i) (y i) (extra x y L b i)
        (armValue e x a y L p)) / denom e a p := by
  let B := armValue e x a y L p
  have stable : Stable e x a y L p := ok.imp_right fun h => ⟨b,g,R,h⟩
  have lhs := (direction h.denomSmooth v).fun_mul ((direction (h.valueSmooth stable) v).sub_const B)
  simp only [atZero,B,sub_self,mul_zero,zero_add] at lhs
  have rhs : HasDerivAt (fun t => ∑ i, row (line p v t i) (e i (line p v t)) (a i)
      (y i) (extra x y L b i) B)
      (∑ i, rowChange (p i) (v i) (e i p) (d i) (a i) (y i) (extra x y L b i) B) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have der : HasDerivAt (fun t => e i (line p v t))
        (e i (line p v 0) * (1-e i (line p v 0)) * d i) 0 := by rw [atZero]; exact de i
    have rowd := rowDeriv (a i) (y i) (extra x y L b i) B
      (hasDerivAt_pi.mp (lineDeriv p v) i) der (by rw [atZero]; exact (h.interior i).1)
    rw [atZero] at rowd
    exact rowd
  have lim := (lineDeriv p v).continuousAt.tendsto
  rw [atZero] at lim
  apply (eq_div_iff h.denomPos.ne').mpr
  rw [mul_comm]
  exact lhs.unique (rhs.congr_of_eventuallyEq (lim.eventually (h.rowIdentity ok B)))

theorem Logistic.controlChange (h : Logistic z a p) (v : I → ℝ) (i : I) :
    HasDerivAt (fun t => control z a i (line p v t))
      (control z a i p * (1-control z a i p) * (-shift z a p v i)) 0 := by
  convert! (h.change v i).const_sub 1 using 1
  unfold control
  ring

end
end CausalEconometrics.Regression
