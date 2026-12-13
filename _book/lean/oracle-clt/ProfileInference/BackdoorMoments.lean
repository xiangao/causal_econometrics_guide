import ProfileInference.BackdoorScore

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} {Z : Ω → Obs}

def AllMom (P : Measure Ω) (f : Ω → ℝ) := ∀ n : ℕ, 0 < n → MemLp f n P

omit [IsProbabilityMeasure P] in
theorem AllMom.mul (a : AllMom P f) (b : AllMom P g) : AllMom P (fun w => f w * g w) := by
  intro n h
  have : ENNReal.HolderTriple (↑(2*n)) (↑(2*n)) (↑n) := by
    constructor
    rw [Nat.cast_mul,Nat.cast_ofNat,← two_mul,ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
  exact (a (2*n) (by omega)).mul (b (2*n) (by omega))

omit [IsProbabilityMeasure P] in
theorem AllMom.add (a : AllMom P f) (b : AllMom P g) : AllMom P (fun w => f w + g w) :=
  fun n h => (a n h).add (b n h)

omit [IsProbabilityMeasure P] in
theorem AllMom.neg (a : AllMom P f) : AllMom P (fun w => -f w) :=
  fun n h => (a n h).neg

omit [IsProbabilityMeasure P] in
theorem AllMom.third (a : AllMom P f) : MemLp f 3 P := by simpa using a 3 (by decide)

theorem constant (c : ℝ) : AllMom P (fun _ => c) := fun _ _ => memLp_const c

omit [IsProbabilityMeasure P] in
theorem normalMom {v : NNReal} (h : HasLaw f (gaussianReal 0 v) P) : AllMom P f := by
  intro n _
  simpa using h.memLp_comp (memLp_id_gaussianReal n)

omit [IsProbabilityMeasure P] in
theorem normalExp (h : HasLaw f (gaussianReal 0 1) P) (t : ℝ) :
    AllMom P (fun w => exp (t * f w)) := by
  intro n hn
  have m := (h.aemeasurable.const_mul t).exp.aestronglyMeasurable
  apply (integrable_norm_rpow_iff m (Nat.cast_ne_zero.mpr hn.ne') (by simp)).mp
  have l := h.integrable_comp (integrable_exp_mul_gaussianReal ((n:ℝ)*t))
  simpa [Function.comp_def,abs_of_pos (exp_pos _),← exp_nat_mul,mul_assoc] using l

omit [IsProbabilityMeasure P] in
theorem signedExp (h : HasLaw f (gaussianReal 0 1) P)
    (mg : Measurable g) (bound : ∀ w, g w ≤ |f w|) : AllMom P (fun w => exp (g w)) := by
  intro n hn
  apply ((normalExp h 1).add (normalExp h (-1)) n hn).mono' mg.exp.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),one_mul,neg_one_mul]
  apply (exp_le_exp.mpr (bound w)).trans
  rcases le_total 0 (f w) with pos | neg
  · rw [abs_of_nonneg pos]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos neg]; exact le_add_of_nonneg_left (exp_pos _).le

/-- Conditional first and second residual moments are encoded by
integrating any integrable quadratic in the regression error. -/
structure Model (P : Measure Ω) (Z : Ω → Obs) : Prop where
  meas : Measurable Z
  covariate : HasLaw (fun w => (Z w).2.1) (gaussianReal 0 1) P
  residual : HasLaw (fun w => err (Z w)) (gaussianReal 0 (1/4)) P
  quadratic : ∀ (F : Obs → ℝ) (a b c : Bool → ℝ → ℝ),
    Integrable (fun w => F (Z w)) P →
    (∀ s, F s = a s.1 s.2.1 + b s.1 s.2.1 * err s + c s.1 s.2.1 * err s ^ 2) →
    (∫ w, F (Z w) ∂P) = ∫ x, probability x * (a true x + c true x / 4) +
      (1 - probability x) * (a false x + c false x / 4) ∂gaussianReal 0 1

theorem Model.moments (h : Model P Z) :
    MemLp (fun w => oracle (Z w)) 3 P ∧ (∀ j, MemLp (fun w => grad j (Z w)) 3 P) ∧
      MemLp (fun w => envelope (Z w)) 3 P := by
  have mx := normalMom h.covariate
  have me := normalMom h.residual
  have ma : AllMom P (fun w => arm (Z w)) := by
    intro n _
    apply MemLp.of_bound (armMeas.comp h.meas).aestronglyMeasurable 1
    filter_upwards with w
    simp only [Function.comp_apply,arm]; split <;> simp
  have ms : AllMom P (fun w => signA (Z w)) := by
    intro n _
    apply MemLp.of_bound (signMeas.comp h.meas).aestronglyMeasurable 1
    filter_upwards with w
    simp only [Function.comp_apply,signA]; split <;> simp
  have mq : AllMom P (fun w => exp (q (Z w))) := by
    have m := signMeas.comp h.meas
    have mz := h.meas
    apply signedExp h.covariate (by unfold q; fun_prop)
    intro w
    unfold q signA
    split
    · simpa using neg_le_abs (Z w).2.1
    · simpa using le_abs_self (Z w).2.1
  have mw := ms.mul ((constant 1).add mq)
  have mr : AllMom P (fun w => radius (Z w)) := (constant 2).add fun n hn => (mx n hn).abs
  have expR : AllMom P (fun w => exp (radius (Z w))) := by
    simp only [radius,exp_add]
    exact (constant _).mul (signedExp h.covariate (g := fun w => |(Z w).2.1|) (by have := h.meas; fun_prop) fun _ => le_rfl)
  refine ⟨((constant 2).add (mw.mul me)).third,?_,?_⟩
  · intro j
    fin_cases j
    · exact (mq.neg.mul me).third
    · exact ((mq.neg.mul me).mul mx).third
    · exact mw.neg.third
    · exact ((constant 1).add (mw.mul ma).neg).third
    · exact (mw.neg.mul mx).third
  · have ab : AllMom P (fun w => |err (Z w)|) := fun n hn => (me n hn).abs
    simp only [envelope,sq]
    exact (((mq.mul expR).mul (mr.mul mr)).mul (ab.add (constant 1))).third

end
end CausalEconometrics.Backdoor
