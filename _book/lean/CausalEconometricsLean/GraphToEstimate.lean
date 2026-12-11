import Mathlib

namespace CausalEconometrics.GraphToEstimate

/-- Binary front-door plug-in: cell means are indexed by treatment first,
then mediator. The contrast factors into mediator uptake and the standardized
within-treatment outcome contrast. -/
theorem binaryFrontDoor (p m1 m0 y00 y01 y10 y11 : ℝ) :
    let mean := fun m => (1-m)*((1-p)*y00+p*y10) + m*((1-p)*y01+p*y11)
    mean m1 - mean m0 = (m1-m0)*((1-p)*(y01-y00)+p*(y11-y10)) := by
  dsimp
  ring

/-- The chapter's mediator effect is 1.5 at either treatment level;
averaging the treatment-specific confounder means removes them from the contrast. -/
theorem simulationACE (p m1 m0 u0 u1 : ℝ) :
    let mean := fun m => (1-m)*((1-p)*u0+p*u1) +
      m*((1-p)*(u0+3/2)+p*(u1+3/2))
    mean m1 - mean m0 = (3/2)*(m1-m0) := by
  dsimp
  ring

/-- Two completions of a single undirected edge. The root is fair and
the child copies its parent with probability 3/4. Truncating the treatment
factor in the reverse DAG leaves the outcome's fair root distribution. -/
theorem unresolvedOrientation :
    let root := fun _ : Bool => (1/2 : ℚ);
    let child := fun (parent value : Bool) => if value = parent then (3/4 : ℚ) else 1/4;
    (∀ a y, root a * child a y = root y * child y a) ∧
    (∀ a, (∑ y, child a y) = 1) ∧
    child true true - child false true = 1/2 ∧
    (∑ y : Bool, (if y then (1:ℚ) else 0) * root y) = 1/2 := by
  decide +kernel

/-- A → Y ← Z, with independent roots. Conditioning on the assigned
treatment in the observed law averages over precisely the same Z law
as intervening on A. Positivity is needed for the treatment comparison. -/
theorem colliderEmptyAdjustment {Z : Type*} [Fintype Z]
    (p : ℝ) (w q : Z → ℝ) (positive : 0 < p) (mass : ∑ z, w z = 1) :
    (∑ z, p*w z*q z) / (∑ z, p*w z) = ∑ z, w z*q z := by
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mass, mul_one]
  field_simp [positive.ne']

/-- Backdoor simulation: with a constant effect and an additive baseline
outcome, the crude contrast misses the effect by the baseline-propensity
covariance divided by the marginal treatment variance. -/
theorem crudeBackdoorGap (effect p baseline joint : ℝ) (hp : 0 < p) (hq : p < 1) :
    (p*effect + joint)/p - (baseline-joint)/(1-p) - effect =
      (joint-p*baseline)/(p*(1-p)) := by
  field_simp [hp.ne', (sub_pos.mpr hq).ne']
  ring

/-- Sensitivity of the binary front-door contrast to an omitted direct
path. In the outcome model add a*d + a*m*k to the original response.
The interventional total gains d+k*m1; within-arm mediator contrasts
only register the interaction in the treated arm. -/
theorem frontDoorDirectPathGap (p m1 m0 u0 u1 b d k : ℝ) :
    let mean := fun m => (1-m)*((1-p)*u0+p*(u1+d)) +
      m*((1-p)*(u0+b)+p*(u1+d+b+k))
    (d+(b+k)*m1-b*m0) - (mean m1 - mean m0) =
      d+k*((1-p)*m1+p*m0) := by
  dsimp
  ring

/-- Sampling error in the binary front-door plug-in, relative to a
population uptake difference d and standardized mediator effect b. -/
theorem frontDoorEstimationError (p m1 m0 y00 y01 y10 y11 d b : ℝ) :
    let mean := fun m => (1-m)*((1-p)*y00+p*y10) + m*((1-p)*y01+p*y11)
    let uptakeError := m1 - m0 - d
    let outcomeError := (1-p)*(y01-y00) + p*(y11-y10) - b
    mean m1 - mean m0 - d*b =
      uptakeError*b + d*outcomeError + uptakeError*outcomeError := by
  dsimp only
  rw [binaryFrontDoor]
  ring

/-- If U also enters the mediator equation, treatment-specific observed
uptake can differ from interventional uptake and the within-arm outcome
contrast includes selection on U. For Y = b*M + h*U plus centered noise,
the four u entries are the cell means of U. -/
theorem frontDoorHiddenMediatorGap (p m1 m0 do1 do0 b h u00 u01 u10 u11 : ℝ) :
    let mean := fun m => (1-m)*((1-p)*(h*u00)+p*(h*u10)) +
      m*((1-p)*(b+h*u01)+p*(b+h*u11))
    mean m1 - mean m0 - b*(do1-do0) =
      b*((m1-m0)-(do1-do0)) + (m1-m0)*h*((1-p)*(u01-u00)+p*(u11-u10)) := by
  dsimp
  ring

/-- Fraction of all ordered row bootstrap draws that omit a specified cell.
The predicate denotes rows outside the cell; draws are uniform with replacement. -/
theorem bootstrapCellOmission {I : Type*} [Fintype I] (outside : I → Prop)
    [DecidablePred outside] (n : ℕ) :
    (Fintype.card {f : Fin n → I // ∀ j, outside (f j)} : ℝ) /
      Fintype.card (Fin n → I) =
      ((Fintype.card {i : I // outside i} : ℝ) / Fintype.card I)^n := by
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : Fin n => outside))]
  simp [Fintype.card_pi, div_pow]

/-- Differentiate the binary front-door functional along any smooth
perturbation of the uptake contrast, treatment share and arm-specific
mediator-outcome contrasts. -/
theorem frontDoorDerivative {d p g0 g1 : ℝ → ℝ} {x dd dp dg0 dg1 : ℝ}
    (hd : HasDerivAt d dd x) (hp : HasDerivAt p dp x)
    (h0 : HasDerivAt g0 dg0 x) (h1 : HasDerivAt g1 dg1 x) :
    HasDerivAt (fun t => d t*((1-p t)*g0 t+p t*g1 t))
      (dd*((1-p x)*g0 x+p x*g1 x) +
       d x*(dp*(g1 x-g0 x)+(1-p x)*dg0+p x*dg1)) x := by
  convert hd.mul (((hp.const_sub 1).mul h0).add (hp.mul h1)) using 1 <;> ring

/-- Add mass t at an observation while rescaling the empirical law by
1-t. In a positive-mass cell the induced mean derivative is the
membership indicator times the centered observation divided by cell mass. -/
theorem cellMeanContaminationDerivative (mass mean member value : ℝ) (positive : 0 < mass) :
    HasDerivAt (fun t : ℝ =>
      (mass*mean + t*(member*value-mass*mean))/(mass + t*(member-mass)))
      (member*(value-mean)/mass) 0 := by
  have linear (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
  have quotient := (linear (mass*mean) (member*value-mass*mean)).div
    (linear mass (member-mass)) (by simpa using positive.ne')
  convert quotient using 1
  simp only [zero_mul, add_zero]
  field_simp
  ring

/-- In the bow model, use the factual treatment and outcome as latent
baseline data. With unrestricted real outcomes every proposed constant
effect admits a completion preserving both factual variables pointwise. -/
theorem bowUnrestrictedEffect {U : Type*} (a : U → Bool) (y : U → ℝ) (c : ℝ) :
    ∃ potential : Bool → U → ℝ,
      (∀ u, potential (a u) u = y u) ∧
      (∀ u, potential true u - potential false u = c) := by
  let code (d : Bool) : ℝ := if d then 1 else 0
  refine ⟨fun d u => y u + c * (code d - code (a u)), ?_, ?_⟩
  · intro u
    simp
  · intro u
    simp only [code, if_true, Bool.false_eq_true, if_false]
    ring

/-- Sharp bounds for the bow with outcomes in [lo,hi]. The factual
contribution f is E[A Y - (1-A) Y]. The two missing conditional means
can be chosen freely, including as constants in the two factual arms. -/
theorem bowBoundedEffect (f p lo hi c : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) :
    (∃ u ∈ Set.Icc lo hi, ∃ v ∈ Set.Icc lo hi,
      c = f + (1-p)*u - p*v) ↔
    c ∈ Set.Icc (f+(1-p)*lo-p*hi) (f+(1-p)*hi-p*lo) := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨ul, uh⟩ := hu
    obtain ⟨vl, vh⟩ := hv
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ul),
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr uh),
      mul_nonneg hp (sub_nonneg.mpr vl), mul_nonneg hp (sub_nonneg.mpr vh)]
  · rintro ⟨lower, upper⟩
    let d := c - (f+(1-p)*lo-p*hi)
    have dl : 0 ≤ d := sub_nonneg.mpr lower
    have dh : d ≤ hi-lo := by dsimp [d]; linarith
    refine ⟨lo+d, ⟨by linarith, by linarith⟩, hi-d, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp [d]
    ring

end CausalEconometrics.GraphToEstimate
