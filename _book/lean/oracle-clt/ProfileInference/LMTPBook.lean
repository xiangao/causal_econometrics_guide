import ProfileInference.LMTPError
import ProfileInference.LMTPInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

def value (a : Bool) : ℝ := if a then 1 else 0

def q₁ (a : Bool) (l : ℝ) := value a + (1/4)*l
def q₂ (a : Bool) (x : Covariates) := value a + second x
def outcome (z : Record) := q₂ z.1.2.2 z.1.1 + 0.3*z.2

theorem finalRegression (h : History) : ∫ e, outcome (h,e) ∂normal = q₂ h.2.2 h.1 := by
  change (∫ e, q₂ h.2.2 h.1 + 0.3*e ∂normal) = _
  have hi : Integrable (fun e => e) normal := IsGaussian.integrable_id
  rw [integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_id_gaussianReal]
  simp

theorem firstRegression (a : Bool) (l : ℝ) : ∫ e, q₂ a (l,e) ∂normal = q₁ a l := by
  have eq (e : ℝ) : q₂ a (l,e) = q₁ a l + (1/2)*e := by
    unfold q₂ q₁ second; ring
  simp_rw [eq]
  have hi : Integrable (fun e => e) normal := IsGaussian.integrable_id
  rw [integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_id_gaussianReal]
  simp

theorem policyMean (a : Bool) : ∫ l, q₁ a l ∂baseline = value a + 1/8 := by
  have hi : Integrable (fun l => l) baseline :=
    continuous_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h : (∫ l, l ∂baseline) = 1/2 := by
    rw [baseline,← intervalIntegral.integral_of_le zero_le_one,integral_id]; norm_num
  unfold q₁
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,h]
  simp
  ring

theorem policyDifference :
    (∫ l, q₁ true l ∂baseline) - (∫ l, q₁ false l ∂baseline) = 1 := by
  rw [policyMean,policyMean]; norm_num [value]

/-- The probability of the second action is conditional on the
observed first action, also on histories that already left the policy. -/
def prob (a : Bool) (h : History) :=
  if a then Real.sigmoid (logOdds h.2.1 h.1) else 1-Real.sigmoid (logOdds h.2.1 h.1)

def policy (a : Bool) (z : Record) : Truth :=
  ⟨cumulative (if z.1.2.1 = a then 2 else 0)
    (if z.1.2.2 = a then (prob a z.1)⁻¹ else 0),
   regression (q₁ a z.1.1.1) (q₁ a z.1.1.1) (q₂ a z.1.1)
     (q₂ z.1.2.2 z.1.1) (outcome z)⟩

theorem policyRow (a : Bool) (z : Record) :
    (policy a z).row = q₁ a z.1.1.1 +
      (if z.1.2.1 = a then z.1.1.2 else 0) +
      (if z.1.2 = (a,a) then 2*(follow a z.1.1)⁻¹*(0.3*z.2) else 0) := by
  rcases z with ⟨⟨x,b,c⟩,e⟩
  cases a <;> cases b <;> cases c <;>
    simp [policy,Truth.row,eif,outcome,q₂,q₁,second,prob,follow] <;> ring

theorem policyInfluence (z : Record) :
    (policy true z).row - (policy false z).row - 1 = oracle z := by
  rw [policyRow,policyRow]
  rcases z with ⟨⟨x,b,c⟩,e⟩
  cases b <;> cases c <;>
    simp [oracle,early,late,middle,loading,q₁,value] <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Record}

def arm (a : Bool) (f : ℕ → ℕ → Ω → Fit) : Arm Record Ω := ⟨policy a,f⟩

/-- Chapter 10, including the common subjects in the two policy fits.
The two fitted arrays may use different fold assignments. -/
theorem bookInterval (s : Sample P population U) {f g : ℕ → ℕ → Ω → Fit}
    (a : (arm true f).Accurate P U) (b : (arm false g).Accurate P U)
    (q : ℝ) (hq : 0 ≤ q) :
    WaldLimits P (contrast (arm true f) (arm false g))
      (fun n t => scoreSE n (fun i => paired (arm true f) (arm false g) n i t))
      1 (Real.sqrt benchmark) q := by
  have e : influence (arm true f) (arm false g) 1 = oracle := funext policyInfluence
  apply pairedInterval s a b _ _ _ variancePositive _ q hq
  all_goals rw [e]
  all_goals first | exact oracleMeas | exact oracleLp | exact oracleMean | exact oracleVariance

end
end CausalEconometrics.LMTP
