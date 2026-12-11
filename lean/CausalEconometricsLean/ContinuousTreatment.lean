import Mathlib

namespace CausalEconometrics.ContinuousTreatment

/-- For a normalized smoothing distribution with zero first centered moment,
the exact smoothing error of the chapter's quadratic curve is proportional
to the second centered moment. This covers any finite quadrature rule. -/
theorem quadraticSmoothing {ι : Type*} [Fintype ι] (w z : ι → ℝ) (d : ℝ)
    (mass : ∑ i, w i = 1) (center : ∑ i, w i*z i = 0) :
    (∑ i, w i*(1+2*(d+z i)-(3/20)*(d+z i)^2)) =
      (1+2*d-(3/20)*d^2) - (3/20)*∑ i, w i*z i^2 := by
  have term (i : ι) : w i*(1+2*(d+z i)-(3/20)*(d+z i)^2) =
      (1+2*d-(3/20)*d^2)*w i + (2-(3/10)*d)*(w i*z i) -
      (3/20)*(w i*z i^2) := by ring
  simp_rw [term]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    mass, center, mul_one, mul_zero, add_zero]

/-- At a population limit with positive mean weight, normalizing the kernel
correction preserves the estimate exactly in these two cases. -/
theorem normalization (plugin residual weight : ℝ) (h : 0 < weight) :
    plugin + residual / weight = plugin + residual ↔ residual = 0 ∨ weight = 1 := by
  rw [add_right_inj, div_eq_iff (ne_of_gt h)]
  constructor
  · intro he
    have hp : residual*(weight-1) = 0 := by linarith [show residual*(weight-1) = residual*weight-residual by ring]
    simpa only [sub_eq_zero] using mul_eq_zero.mp hp
  · rintro (rfl | rfl) <;> simp

/-- At zero a uniform dose on [0,1] overlaps only the positive half of
a uniform kernel of half-width h in (0,1]. For a constant unit residual
the raw correction equals that half mass; the normalized correction is one. -/
theorem boundaryUniformCorrection (h : ℝ) (width : h ∈ Set.Ioc 0 1) :
    let overlap := ∫ _ : ℝ in (0 : ℝ)..min h 1, (1/(2*h))
    overlap = 1/2 ∧ overlap / overlap = 1 := by
  dsimp only
  rw [min_eq_left width.2, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have half : h * (1 / (2*h)) = 1/2 := by field_simp [width.1.ne']; ring
  rw [half]
  norm_num

/-- Within one uniform-kernel bandwidth of the lower support boundary,
normalization integrates an affine residual at the midpoint of the
surviving window. The bias vanishes at the first full window. -/
theorem boundaryAffineBias (d h a slope : ℝ) (hd : 0 ≤ d) (hh : 0 < h)
    (left : d ≤ h) (right : d+h ≤ 1) :
    let lo := max 0 (d-h)
    let hi := min 1 (d+h)
    (∫ x in lo..hi, a+slope*x) / (hi-lo) - (a+slope*d) = slope*(h-d)/2 := by
  dsimp only
  rw [max_eq_left (by linarith), min_eq_right right, sub_zero,
    intervalIntegral.integral_add (f := fun _ : ℝ => a) (g := fun x : ℝ => slope*x) (continuous_const.intervalIntegrable ..)
      ((continuous_const.mul continuous_id).intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), smul_eq_mul]
  field_simp [show d+h ≠ 0 by linarith]
  ring

/-- Moving a Gaussian kernel target from d to d+s multiplies the
relative weight of doses x versus y by exp(s*(x-y)/h^2). Fixed positive
inverse-density factors and the common normalization cancel in this ratio. -/
theorem gaussianDoseWeightTilt (x y d s h : ℝ) (hh : h ≠ 0) :
    let kernel := fun a t : ℝ => Real.exp (-((a-t)^2)/(2*h^2))
    (kernel x (d+s) / kernel y (d+s)) / (kernel x d / kernel y d) =
      Real.exp (s*(x-y)/h^2) := by
  dsimp only
  simp_rw [← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- Two-period static policies in the LMTP example, averaging under a
probability measure. The policy fixes the second treatment, and both
post-intervention innovations have mean zero. -/
theorem policyMean {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (l e u : Ω → ℝ) (a : ℝ)
    (hl : MeasureTheory.Integrable l μ) (he : MeasureTheory.Integrable e μ)
    (hu : MeasureTheory.Integrable u μ) (meanL : ∫ x, l x ∂μ = 1/2)
    (meanE : ∫ x, e x ∂μ = 0) (meanU : ∫ x, u x ∂μ = 0) :
    (∫ x, a + (1/4 : ℝ)*l x + e x + u x ∂μ) = a+1/8 := by
  have h₁ : MeasureTheory.Integrable (fun x => a + (1/4 : ℝ)*l x) μ := (MeasureTheory.integrable_const (μ := μ) a).add (hl.const_mul _)
  have h₂ : MeasureTheory.Integrable (fun x => a + (1/4 : ℝ)*l x + e x) μ := h₁.add he
  rw [MeasureTheory.integral_add h₂ hu, MeasureTheory.integral_add h₁ he,
    MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hl.const_mul _),
    MeasureTheory.integral_const_mul, meanL, meanE, meanU, MeasureTheory.integral_const]
  simp
  ring

open MeasureTheory

/-- Equation 3 at a fixed covariate profile, integrating the conditional
outcome mean against the true dose density. The bias has a smoothing
term for the outcome-model error and an interaction of both model errors. -/
theorem kernelDrift (ν : Measure ℝ) (K p q m f : ℝ → ℝ) (d : ℝ)
    (support : ∀ᵐ a ∂ν, K a ≠ 0 → q a ≠ 0)
    (smooth : Integrable (fun a => K a*(m a-f a)) ν)
    (interaction : Integrable (fun a => K a*(m a-f a)*((p a-q a)/q a)) ν) :
    f d + (∫ a, K a*(m a-f a)*p a/q a ∂ν) - m d =
      ((∫ a, K a*(m a-f a) ∂ν) - (m d-f d)) +
        ∫ a, K a*(m a-f a)*((p a-q a)/q a) ∂ν := by
  have split : (∫ a, K a*(m a-f a)*p a/q a ∂ν) =
      (∫ a, K a*(m a-f a) ∂ν) + ∫ a, K a*(m a-f a)*((p a-q a)/q a) ∂ν := by
    rw [← integral_add smooth interaction]
    apply integral_congr_ae
    filter_upwards [support] with a ha
    by_cases hk : K a = 0
    · simp [hk]
    · field_simp [ha hk]
      <;> ring
  rw [split]
  ring

/-- Fixed-dose GPS adjustment with finitely many baseline profiles,
grouped by equal conditional density at the target dose. The outcome
mean is the dose-specific conditional mean supplied by identification.
The dose itself is continuous; the ratio uses densities at the dose. -/
theorem gpsStandardization {G X : Type*} [Fintype G] [Fintype X]
    (mass mean : G → X → ℝ) (density : G → ℝ)
    (overlap : ∀ g, 0 < density g) (groups : ∀ g, 0 < ∑ x, mass g x) :
    (∑ g, (∑ x, mass g x) *
      ((∑ x, mass g x * density g * mean g x)/(∑ x, mass g x * density g))) =
      ∑ g, ∑ x, mass g x * mean g x := by
  apply Finset.sum_congr rfl
  intro g _
  have numer : (∑ x, mass g x * density g * mean g x) =
      (∑ x, mass g x * mean g x) * density g := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [numer, ← Finset.sum_mul]
  field_simp [(groups g).ne', (overlap g).ne']
  <;> ring

/-- At a fixed dose, the joint outcome moment density over baseline
profiles is r*m. Grouping by the score amounts to conditioning this
moment and its density on the score sigma-algebra. Their ratio has the
same population mean as m, for arbitrary baseline distributions. -/
theorem gpsConditionalStandardization {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : MeasurableSpace Ω} (hs : s ≤ m₀)
    (r m : Ω → ℝ) (score : StronglyMeasurable[s] r)
    (overlap : ∀ᵐ x ∂μ, 0 < r x) (hr : Integrable r μ)
    (hm : Integrable m μ) (joint : Integrable (r*m) μ) :
    (∫ x, (μ[r*m|s]) x / (μ[r|s]) x ∂μ) = ∫ x, m x ∂μ := by
  have pull := condExp_mul_of_stronglyMeasurable_left score joint hm
  have denom := condExp_of_stronglyMeasurable hs score hr
  rw [← integral_condExp hs (f := m)]
  apply integral_congr_ae
  filter_upwards [pull,overlap] with x hx hp
  rw [denom,hx,Pi.mul_apply,mul_div_cancel_left₀ _ hp.ne']

/-- Under atomless assignment, two deterministic potential-outcome
curves can induce the same observed joint law while disagreeing by one
at a prespecified dose. Assignment is the identity on the dose space;
observed outcomes are obtained by evaluating each curve at assignment. -/
theorem singleDoseWitness (μ : Measure ℝ) [NoAtoms μ] (d : ℝ) :
    let spike := fun a : ℝ => if a = d then (1 : ℝ) else 0
    Measure.map (fun a : ℝ => (a,spike a)) μ =
      Measure.map (fun a : ℝ => (a,(0 : ℝ))) μ ∧ spike d = 1 := by
  intro spike
  refine ⟨Measure.map_congr ?_, by simp [spike]⟩
  filter_upwards [(Set.countable_singleton d).ae_not_mem μ] with a ha
  simpa [spike] using (show a ≠ d from ha)

/-- On a full-support dose domain, a continuous version of the response
curve is determined everywhere by its almost-everywhere values. -/
theorem continuousDoseUnique (μ : Measure ℝ) [μ.IsOpenPosMeasure]
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (same : f =ᵐ[μ] g) :
    ∀ d, f d = g d := fun d => congrFun (Measure.eq_of_ae_eq same hf hg) d

/-- One step of the static-regime recursion. old is the cumulative
indicator/propensity weight through the previous period. The arm outcome
is the next regression multiplied by the current treatment indicator. -/
private theorem backwardStep {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : MeasurableSpace Ω} (hist : h ≤ m₀)
    (old p arm q : Ω → ℝ) (weight : StronglyMeasurable[h] (fun x => old x / p x))
    (positive : ∀ᵐ x ∂μ, p x ≠ 0) (moment : μ[arm|h] =ᵐ[μ] p*q)
    (ha : Integrable arm μ) (hw : Integrable ((fun x => old x/p x)*arm) μ) :
    (∫ x, (old x/p x)*arm x ∂μ) = ∫ x, old x*q x ∂μ := by
  have pull := condExp_mul_of_stronglyMeasurable_left weight hw ha
  have eq : μ[((fun x => old x/p x)*arm)|h] =ᵐ[μ] old*q := by
    filter_upwards [pull, moment, positive] with x hw hm hp
    rw [hw,Pi.mul_apply,hm,Pi.mul_apply,Pi.mul_apply]
    field_simp [hp] <;> ring
  simpa only [integral_condExp hist,Pi.mul_apply] using integral_congr_ae eq

/-- Two-period static-regime IPW equals the backward regression mean.
a and b are indicators of following the assigned doses. q₂ and q₁ are
the two history-specific regressions characterized by the arm moments. -/
theorem twoPeriodRegression {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h₁ h₂ : MeasurableSpace Ω}
    (nested : h₁ ≤ h₂) (hist : h₂ ≤ m₀)
    (a b p r y q₁ q₂ : Ω → ℝ)
    (w₁ : StronglyMeasurable[h₁] (fun x => 1 / p x))
    (w₂ : StronglyMeasurable[h₂] (fun x => (a x/p x)/r x))
    (hp : ∀ᵐ x ∂μ, p x ≠ 0) (hr : ∀ᵐ x ∂μ, r x ≠ 0)
    (last : μ[b*y|h₂] =ᵐ[μ] r*q₂) (first : μ[a*q₂|h₁] =ᵐ[μ] p*q₁)
    (hy : Integrable (b*y) μ) (hq : Integrable (a*q₂) μ)
    (i₂ : Integrable ((fun x => (a x/p x)/r x)*(b*y)) μ)
    (i₁ : Integrable ((fun x => 1/p x)*(a*q₂)) μ) :
    (∫ x, ((a x/p x)/r x)*(b x*y x) ∂μ) = ∫ x, q₁ x ∂μ := by
  letI : MeasurableSpace Ω := m₀
  have second := backwardStep μ hist (fun x => a x/p x) r (b*y) q₂ w₂ hr last hy i₂
  have one := backwardStep μ (nested.trans hist) (fun _ => 1) p (a*q₂) q₁ w₁ hp first hq i₁
  simp only [Pi.mul_apply, one_mul] at second one
  rw [second, ← one]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

/-- One decision in a finite history model. The history may include the
entire past, so the transition need not be Markov in the latest covariate. -/
structure PolicyStep (H A : Type*) where
  natural : H → A → ℝ
  assign : H → A → A
  transition : H → A → H → ℝ

/-- Generate the next history under the assigned dose, averaging over
the natural dose that arises at the current policy-generated history. -/
def PolicyStep.forward {H A : Type*} [Fintype H] [Fintype A]
    (s : PolicyStep H A) (mass : H → ℝ) (k : H) : ℝ :=
  ∑ h, ∑ a, mass h * s.natural h a * s.transition h (s.assign h a) k

def PolicyStep.backward {H A : Type*} [Fintype H] [Fintype A]
    (s : PolicyStep H A) (q : H → ℝ) (h : H) : ℝ :=
  ∑ a, s.natural h a * ∑ k, s.transition h (s.assign h a) k * q k

/-- Equation LMTP for any finite number of decisions. Forward policy
generation and backward regression give the same marginal outcome mean
when supplied the same natural-dose and intervention transition laws. -/
theorem finitePolicyRecursion {H A : Type*} [Fintype H] [Fintype A]
    (steps : List (PolicyStep H A)) (mass outcome : H → ℝ) :
    (∑ k, (steps.foldl (fun m s => s.forward m) mass) k * outcome k) =
      ∑ h, mass h * (steps.foldr (fun s q => s.backward q) outcome) h := by
  induction steps generalizing mass with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, PolicyStep.forward, PolicyStep.backward]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- At one supported history, record each unit's natural dose and its
potential next state under every dose. Consistency defines the observed
next state. Conditional exchangeability factors the joint event for
each assigned dose and potential next state. The modified policy needs
overlap only for doses to which it sends positive-mass natural arms. -/
theorem observedPolicyStep {I A H : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] [DecidableEq H]
    (w : I → ℝ) (natural : I → A) (next : I → A → H) (d : A → A) (k : H) :
    let arm := fun a => ∑ i, if natural i = a then w i else 0
    let law := fun b => ∑ i, if next i b = k then w i else 0
    let joint := fun a b => ∑ i, if natural i = a ∧ next i b = k then w i else 0
    let observed := fun a => ∑ i, if natural i = a ∧ next i (natural i) = k then w i else 0
    (∀ a b, joint a b = arm a * law b) →
    (∀ a, arm a ≠ 0 → arm (d a) ≠ 0) →
    (∑ i, if next i (d (natural i)) = k then w i else 0) =
      ∑ a, arm a * (observed (d a) / arm (d a)) := by
  intro arm law joint observed independent overlap
  have same (a : A) : observed a = joint a a := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : natural i = a <;> simp [e]
  calc
    _ = ∑ a, joint a (d a) := by
      dsimp [joint]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (natural i)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [same, independent, independent]
      by_cases h : arm a = 0
      · simp [h]
      · rw [mul_div_cancel_left₀ _ (overlap a h)]

private theorem positiveTerm {J : Type*} [Fintype J] (f : J → ℝ) (hf : 0 < ∑ i, f i) :
      ∃ i, 0 < f i := by
    by_contra! hall
    exact (not_le_of_gt hf) (Finset.sum_nonpos (fun j _ => hall j))

/-- A policy cannot reach an unsupported next history when every
reassigned dose is observed at that history and both arms use the same
next-state law. The observed process uses the natural dose unchanged. -/
theorem policySupportStep {H A : Type*} [Fintype H] [Fintype A]
    (s : PolicyStep H A) (m o : H → ℝ) (hm : ∀ h, 0 ≤ m h)
    (ho : ∀ h, 0 ≤ o h) (supported : ∀ h, 0 < m h → 0 < o h)
    (hn : ∀ h a, 0 ≤ s.natural h a) (ht : ∀ h a k, 0 ≤ s.transition h a k)
    (overlap : ∀ h a, 0 < m h → 0 < s.natural h a → 0 < s.natural h (s.assign h a))
    (k : H) (reached : 0 < s.forward m k) :
    0 < ({s with assign := fun _ a => a} : PolicyStep H A).forward o k := by
  classical
  unfold PolicyStep.forward at *
  obtain ⟨h, hh⟩ := positiveTerm (fun h : H => ∑ a, m h * s.natural h a * s.transition h (s.assign h a) k) reached
  obtain ⟨a, ha⟩ := positiveTerm (fun a : A => m h * s.natural h a * s.transition h (s.assign h a) k) hh
  have prod := pos_of_mul_pos_left ha (ht h (s.assign h a) k)
  have hmpos := pos_of_mul_pos_left prod (hn h a)
  have hapos := pos_of_mul_pos_right prod (hm h)
  have htrans := pos_of_mul_pos_right ha (mul_nonneg (hm h) (hn h a))
  let b := s.assign h a
  have active : 0 < o h * s.natural h b * s.transition h b k :=
    mul_pos (mul_pos (supported h hmpos) (overlap h a hmpos hapos)) htrans
  have term (j : H) (i : A) : 0 ≤ o j * s.natural j i * s.transition j i k :=
    mul_nonneg (mul_nonneg (ho j) (hn j i)) (ht j i k)
  exact (active.trans_le (Finset.single_le_sum (fun i _ => term h i) (Finset.mem_univ b))).trans_le
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => term j i)) (Finset.mem_univ h))

/-- At a fixed baseline, randomize the first natural dose independently
of the full future response type. After a dose-only reassignment, compare
units at the same assigned dose b and intermediate history. The mean of
any future response at that history agrees across the two processes. -/
theorem transportedHistoryMean {A U : Type*} [Fintype A] [Fintype U] [DecidableEq A]
    (arm : A → ℝ) (typeMass : U → ℝ) (joint : A → U → ℝ)
    (independent : ∀ a u, joint a u = arm a * typeMass u)
    (assign : A → A) (b : A) (history : U → Prop) [DecidablePred history]
    (future : U → ℝ)
    (observed : arm b ≠ 0) (reached : (∑ a, if assign a = b then arm a else 0) ≠ 0) :
    let policy := fun u => ∑ a, if assign a = b then joint a u else 0
    let avg := fun (w : U → ℝ) =>
      (∑ u, if history u then w u * future u else 0) /
      (∑ u, if history u then w u else 0)
    avg policy = avg (joint b) := by
  intro policy avg
  let mass := ∑ a, if assign a = b then arm a else 0
  have pool (u : U) : policy u = mass * typeMass u := by
    dsimp [policy, mass]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp [independent]
  have scale (c : ℝ) (hc : c ≠ 0) :
      avg (fun u => c * typeMass u) = avg typeMass := by
    dsimp [avg]
    simp_rw [mul_assoc, ← mul_ite_zero, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc
  rw [show policy = fun u => mass * typeMass u from funext pool,
      show joint b = fun u => arm b * typeMass u from funext (independent b),
      scale mass reached, scale (arm b) observed]

/-- A fixed, fully recorded history has one covariate requirement and
one assigned-dose probability at each decision. Under sequential
randomization the latter may depend on the recorded past, but is
constant across response types compatible with that past. -/
structure HistoryFactor (U : Type*) where
  compatible : U → Bool
  observed : ℝ
  policy : ℝ

def historyLikelihood {U : Type*} (prob : HistoryFactor U → ℝ)
    (u : U) : List (HistoryFactor U) → ℝ
  | [] => 1
  | s :: rest => if s.compatible u then prob s * historyLikelihood prob u rest else 0

/-- Conditioning on a complete history selects the same response types
under the two processes at any finite horizon. Dose probabilities cancel
even when they vary with earlier covariates and assigned doses. -/
theorem fullHistoryTransport {U : Type*} [Fintype U]
    (path : List (HistoryFactor U)) (prior response : U → ℝ)
    (overlap : ∀ s ∈ path, s.observed ≠ 0 ∧ s.policy ≠ 0) :
    let mean := fun prob =>
      (∑ u, historyLikelihood prob u path * prior u * response u) /
      (∑ u, historyLikelihood prob u path * prior u)
    mean HistoryFactor.policy = mean HistoryFactor.observed := by
  intro mean
  have factor (prob : HistoryFactor U → ℝ) (u : U) :
      historyLikelihood prob u path =
        (path.map prob).prod * historyLikelihood (fun _ => 1) u path := by
    induction path with
    | nil => simp [historyLikelihood]
    | cons s rest ih =>
      by_cases h : s.compatible u <;> simp_all [historyLikelihood, mul_assoc]
  have cancel (prob : HistoryFactor U → ℝ) (pos : ∀ s ∈ path, prob s ≠ 0) :
      mean prob = mean (fun _ => 1) := by
    have nz : (path.map prob).prod ≠ 0 := by
      apply List.prod_ne_zero
      simpa using (show ∀ s ∈ path, ¬ prob s = 0 from pos)
    dsimp [mean]
    simp_rw [factor prob, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ nz
  exact (cancel _ (fun s hs => (overlap s hs).2)).trans
    (cancel _ (fun s hs => (overlap s hs).1)).symm

/-- Within a baseline stratum, the dose has density r and is independent
of the response type. Consistency evaluates the potential response at
the drawn dose. Testing against any integrable marked dose function
gives the observed outcome moment density relative to the reference law. -/
theorem continuousDoseMoment {U : Type*} [MeasurableSpace U]
    (ν : Measure ℝ) (μ : Measure U) [IsProbabilityMeasure μ]
    (r : ℝ → ENNReal) (hr : Measurable r) (finite : ∀ᵐ d ∂ν, r d < ⊤)
    [IsProbabilityMeasure (ν.withDensity r)]
    (y : ℝ → U → ℝ) (test : ℝ → ℝ)
    (integrable : Integrable (fun z : ℝ × U => test z.1 * y z.1 z.2)
      ((ν.withDensity r).prod μ)) :
    (∫ z : ℝ × U, test z.1 * y z.1 z.2 ∂(ν.withDensity r).prod μ) =
      ∫ d, test d * ((r d).toReal * ∫ u, y d u ∂μ) ∂ν := by
  rw [integral_prod _ integrable, integral_withDensity_eq_integral_toReal_smul hr finite]
  apply integral_congr_ae
  filter_upwards with d
  rw [integral_const_mul]
  simp only [smul_eq_mul]
  ring

/-- At a supported target dose, equality of all observed outcome totals
determines a response curve continuous there. Support is local and may
be one-sided, as at the boundary of an assignment interval. -/
theorem supportedDoseIdentification (law : Measure ℝ) (f g : ℝ → ℝ) (d : ℝ)
    (hf : Integrable f law) (hg : Integrable g law)
    (totals : ∀ s : Set ℝ, MeasurableSet s → law s < ⊤ →
      (∫ x in s, f x ∂law) = ∫ x in s, g x ∂law)
    (support : ∀ s ∈ nhds d, law s ≠ 0) (cf : ContinuousAt f d) (cg : ContinuousAt g d) :
    f d = g d := by
  have same := Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg totals
  by_contra different
  have nearby : ∀ᶠ x in nhds d, f x ≠ g x := by
    simpa [sub_ne_zero] using (cf.sub cg).eventually_ne (sub_ne_zero.mpr different)
  exact support _ nearby (ae_iff.mp same)

/-- Linear projection of the quadratic response on dose. z is dose
minus its mean. The third central moment controls the difference from
the mean derivative when the remaining outcome term is orthogonal to dose. -/
theorem quadraticProjectionSlope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z u : Ω → ℝ) (m : ℝ) (iz : Integrable z μ)
    (i₂ : Integrable (fun x => z x^2) μ) (i₃ : Integrable (fun x => z x^3) μ)
    (iu : Integrable (fun x => z x*u x) μ)
    (center : ∫ x, z x ∂μ = 0) (orth : ∫ x, z x*u x ∂μ = 0)
    (pos : 0 < ∫ x, z x^2 ∂μ) :
    (∫ x, z x*(1+2*(m+z x)-(3/20)*(m+z x)^2+u x) ∂μ)/(∫ x, z x^2 ∂μ) =
      2-(3/10)*m-(3/20)*(∫ x, z x^3 ∂μ)/(∫ x, z x^2 ∂μ) := by
  let a := 1+2*m-(3/20)*m^2
  let b := 2-(3/10)*m
  have expand (x) : z x*(1+2*(m+z x)-(3/20)*(m+z x)^2+u x) =
      a*z x + b*z x^2 - (3/20)*z x^3 + z x*u x := by dsimp [a,b]; ring
  have first : Integrable (fun x => a*z x + b*z x^2) μ :=
    (iz.const_mul a).add (i₂.const_mul b)
  have second : Integrable (fun x => a*z x + b*z x^2 -(3/20)*z x^3) μ :=
    first.sub (i₃.const_mul _)
  simp_rw [expand]
  rw [integral_add second iu, integral_sub first (i₃.const_mul _),
    integral_add (iz.const_mul _) (i₂.const_mul _)]
  simp only [integral_const_mul, center, orth, mul_zero, zero_add, add_zero]
  dsimp [b]
  field_simp [pos.ne'] <;> ring

/-- Swapping the iid covariates preserves dose but reverses their
outcome contribution. Its integral vanishes in every measurable dose
stratum (or against any integrable function of dose). -/
theorem symmetricDoseCancellation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (swap : Ω → Ω) (pres : MeasurePreserving swap μ μ)
    (dose residual : Ω → ℝ) (weight : ℝ → ℝ)
    (same : ∀ ω, dose (swap ω) = dose ω)
    (opposite : ∀ ω, residual (swap ω) = -residual ω)
    (integrable : Integrable (fun ω => weight (dose ω)*residual ω) μ) :
    ∫ ω, weight (dose ω)*residual ω ∂μ = 0 := by
  have h := integral_map pres.aemeasurable
    (f := fun ω => weight (dose ω)*residual ω)
    (pres.map_eq.symm ▸ integrable.aestronglyMeasurable)
  rw [pres.map_eq] at h
  simp_rw [same, opposite, mul_neg, integral_neg] at h
  linarith

/-- Given the population slope at the mean dose and the intercept normal
equation, express the misspecification error over the whole dose curve. -/
theorem quadraticLineError (mean variance intercept d : ℝ)
    (meanFit : intercept + (2-3/10*mean)*mean =
      1+2*mean-3/20*(mean^2+variance)) :
    intercept + (2-3/10*mean)*d - (1+2*d-3/20*d^2) =
      3/20*((d-mean)^2-variance) := by
  linarith only [meanFit]

/-- A cap removes the excess over the threshold from each weight.
The change in a weighted total applies this excess to the same observations. -/
theorem cappedWeightLoss {I : Type*} [Fintype I] (w y : I → ℝ) (cap : ℝ) :
    (∑ i, w i * y i) - (∑ i, min (w i) cap * y i) =
    ∑ i, max (w i - cap) 0 * y i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w i ≤ cap
  · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    ring

/-- Delete one residual from a normalized dose correction and renormalize
the remaining weights, keeping both fitted nuisance models fixed. -/
theorem doseCorrectionDeletion {I : Type*} [Fintype I] [DecidableEq I]
    (w r : I → ℝ) (j : I) (unit : ∑ i, w i = 1) (remain : w j < 1) :
    let correction := ∑ i, w i * r i
    let without := (∑ i ∈ Finset.univ.erase j, w i * r i) /
      (∑ i ∈ Finset.univ.erase j, w i)
    without - correction = (w j / (1-w j)) * (correction-r j) := by
  intro correction without
  have mass := Finset.sum_erase_add (s := Finset.univ) w (Finset.mem_univ j)
  have total := Finset.sum_erase_add (s := Finset.univ) (fun i => w i*r i) (Finset.mem_univ j)
  rw [unit] at mass
  change _ + _ = correction at total
  dsimp only at total
  dsimp only [without]
  rw [show ∑ i ∈ Finset.univ.erase j, w i = 1-w j by linarith,
      show ∑ i ∈ Finset.univ.erase j, w i*r i = correction-w j*r j by linarith]
  field_simp [(sub_pos.mpr remain).ne']
  ring

end CausalEconometrics.ContinuousTreatment
namespace CausalEconometrics.ContinuousTreatment
/-- With least squares, the prediction weights lie in the design space,
and the residualized kernel weights are orthogonal to every design column. -/
theorem doseLinearWeightNorm {I K : Type*} [Fintype I] [Fintype K]
    (x : I → K → ℝ) (b : K → ℝ) (res : I → ℝ)
    (normal : ∀ k, ∑ i, res i*x i k = 0) :
    let pred := fun i => ∑ k, x i k*b k
    ∑ i, (pred i+res i)^2 = (∑ i, (pred i)^2) + ∑ i, (res i)^2 := by
  intro pred
  have orth : ∑ i, res i*pred i = 0 := by
    dsimp [pred]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, normal, zero_mul, Finset.sum_const_zero]
  simp_rw [show ∀ i, (pred i+res i)^2 = (pred i)^2+(res i)^2+2*(res i*pred i) by intro i;ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, orth]
  ring
end CausalEconometrics.ContinuousTreatment
namespace CausalEconometrics.ContinuousTreatment
/-- If the outcome mean belongs to the fitted design, feature balance
reproduces its standardized mean for the target covariate distribution. -/
theorem doseDesignReproduction {I K : Type*} [Fintype I] [Fintype K]
    (x : I → K → ℝ) (w : I → ℝ) (target β : K → ℝ)
    (balance : ∀ k, ∑ i, w i*x i k = target k) :
    ∑ i, w i*(∑ k, x i k*β k) = ∑ k, target k*β k := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, balance]
end CausalEconometrics.ContinuousTreatment
namespace CausalEconometrics.ContinuousTreatment
/-- Conditional second moment of the signed final-outcome innovation for
two disjoint static treatment paths with inverse path-probability weights. -/
theorem staticPathNoiseVariance (p q1 q0 v1 v0 : ℝ) (hp : 0 < p)
    (hu : p < 1) (h1 : 0 < q1) (h0 : 0 < q0) :
    p*q1*(1/(p*q1))^2*v1+(1-p)*q0*(-1/((1-p)*q0))^2*v0 =
      v1/(p*q1)+v0/((1-p)*q0) := by
  field_simp [hp.ne', (sub_pos.mpr hu).ne', h1.ne', h0.ne']
  <;> ring
end CausalEconometrics.ContinuousTreatment
