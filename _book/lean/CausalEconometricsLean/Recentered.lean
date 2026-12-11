import Mathlib

namespace CausalEconometrics.Recentered

/-- Within a fixed exposure stratum, average over possible shock assignments.
Under conditional mean exogeneity the error mean is constant across draws. -/
theorem recenteredMoment {G : Type*} [Fintype G] (p z err : G → ℝ) (m : ℝ)
    (mass : ∑ g, p g = 1) (exog : ∀ g, p g ≠ 0 → err g = m) :
    (∑ g, p g * ((z g - ∑ h, p h * z h) * err g)) = 0 := by
  let μ := ∑ h, p h * z h
  have replace (g : G) : p g*((z g-μ)*err g) = (p g*z g-p g*μ)*m := by
    by_cases h : p g = 0
    · simp [h]
    · rw [exog g h]
      ring
  change (∑ g, p g*((z g-μ)*err g)) = 0
  simp_rw [replace]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul,
    show (∑ g, p g*z g) = μ from rfl, sub_self, zero_mul]

/-- For linear exposure formulas one can take the assignment average
component by component, even when assignments are dependent. -/
theorem linearExposureMean {G K : Type*} [Fintype G] [Fintype K]
    (p : G → ℝ) (s : K → ℝ) (draw : G → K → ℝ) :
    (∑ g, p g * ∑ k, s k * draw g k) = ∑ k, s k * ∑ g, p g * draw g k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem commonShockMean {G K : Type*} [Fintype G] [Fintype K]
    (p : G → ℝ) (s : K → ℝ) (draw : G → K → ℝ) (m : ℝ)
    (common : ∀ k, ∑ g, p g * draw g k = m) :
    (∑ g, p g * ∑ k, s k * draw g k) = (∑ k, s k)*m := by
  rw [linearExposureMean]
  simp_rw [common, Finset.sum_mul]

/-- When exposure itself is the treatment, expressing the outcome in
terms of recentered exposure changes the coefficient on density. -/
theorem recenteredExposureOutcome (direct spill density prob own exposure nearby err : ℝ) :
    direct*own + spill*exposure + density*nearby + err =
      direct*own + spill*(exposure-prob*nearby) +
      (density+spill*prob)*nearby + err := by ring

theorem dewormDensity (own exposure nearby err : ℝ) :
    (5/100)*own + (3/100)*exposure - (2/100)*nearby + err =
      (5/100)*own + (3/100)*(exposure-nearby/3) - (1/100)*nearby + err := by ring

/-- Within one exchangeable sector-period block, every reassignment
preserves the total shock. If each industry's expected shock is common,
its value must therefore be the observed block mean. -/
theorem reshuffleBlockMean {A K : Type*} [Fintype A] [Fintype K] [Nonempty K]
    (p : A → ℝ) (perm : A → Equiv.Perm K) (shock : K → ℝ) (m : ℝ)
    (mass : ∑ a, p a = 1) (exchange : ∀ k, ∑ a, p a*shock (perm a k) = m) :
    m = (∑ k, shock k)/(Fintype.card K : ℝ) := by
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℝ) ≠ 0)).2
  have h : (∑ k, ∑ a, p a*shock (perm a k)) = ∑ k, shock k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Equiv.sum_comp, ← Finset.sum_mul, mass, one_mul]
  simpa [exchange, mul_comm, nsmul_eq_mul] using h

/-- Pooling assignments for one zone in the two-zone trade example.
With a fixed baseline and a zone-specific linear exposure effect, its
first-stage moment is its design variance and its reduced-form moment
is that same variance times its effect. -/
theorem zoneExposureMoments {A : Type*} [Fintype A] (p z : A → ℝ)
    (base effect : ℝ) (mass : ∑ a, p a = 1) :
    let m := ∑ a, p a * z a
    let v := ∑ a, p a * (z a - m)^2
    (∑ a, p a * (z a - m) * z a) = v ∧
    (∑ a, p a * (z a - m) * (base + effect*z a)) = v * effect := by
  intro m v
  have centered : ∑ a, p a * (z a - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]
    exact sub_self m
  have stage : (∑ a, p a * (z a - m) * z a) = v := by
    have split (a : A) : p a * (z a - m) * z a =
        p a * (z a - m)^2 + p a * (z a - m) * m := by ring
    simp_rw [split]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, centered, zero_mul, add_zero]
  refine ⟨stage, ?_⟩
  have split (a : A) : p a * (z a - m) * (base + effect*z a) =
      p a * (z a - m) * base + p a * (z a - m) * z a * effect := by ring
  simp_rw [split]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, centered,
    zero_mul, zero_add, stage]

/-- Conditional on one school's assignment, a fixed treatment count
leaves fewer slots for the other schools. Equal conditional assignment
probabilities determine expected weighted exposure for any neighborhood. -/
theorem conditionalSchoolExposure {A K : Type*} [Fintype A] [Fintype K] [Nonempty K]
    (p : A → ℝ) (assign : A → K → ℝ) (pupils : K → ℝ) (slots own q : ℝ)
    (mass : ∑ a, p a = 1) (count : ∀ a, ∑ k, assign a k = slots-own)
    (equal : ∀ k, ∑ a, p a*assign a k = q) :
    (∑ a, p a*(∑ k, pupils k*assign a k)) =
      (∑ k, pupils k)*((slots-own)/(Fintype.card K : ℝ)) := by
  have tot : (Fintype.card K : ℝ)*q = slots-own := by
    calc
      _ = ∑ k : K, q := by simp [nsmul_eq_mul]
      _ = ∑ k, ∑ a, p a*assign a k := Finset.sum_congr rfl (fun k _ => (equal k).symm)
      _ = ∑ a, p a*(∑ k, assign a k) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = _ := by simp_rw [count]; rw [← Finset.sum_mul, mass, one_mul]
  have hq : q = (slots-own)/(Fintype.card K : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℝ) ≠ 0)).2
    linarith
  simp_rw [Finset.mul_sum, mul_left_comm (p _) (pupils _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, equal, ← Finset.sum_mul, hq]

/-- Within an equally likely finite shock design at fixed exposure, compare
a centered candidate z with the centered conditional treatment prediction.
The treatment input is the conditional mean at each assignment. -/
theorem optimalCenteredPrediction {G : Type*} [Fintype G]
    (z prediction : G → ℝ) (mean : ℝ) (center : ∑ g, z g = 0) :
    (∑ g, z g * prediction g)^2 ≤
      (∑ g, (z g)^2) * ∑ g, (prediction g - mean)^2 := by
  have same : (∑ g, z g * (prediction g - mean)) = ∑ g, z g * prediction g := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, center, zero_mul, sub_zero]
  rw [← same]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun g => prediction g - mean)

/-- Each two-sided randomization comparison is a quadratic sign condition
in the hypothesized slope. Denominators are the positive instrument sums of squares. -/
theorem reshuffleComparison (a c v a₀ c₀ v₀ b : ℝ) (hv : 0 < v) (hv₀ : 0 < v₀) :
    |a₀-b*c₀|/v₀ ≤ |a-b*c|/v ↔
      0 ≤ ((a-b*c)*v₀-(a₀-b*c₀)*v)*((a-b*c)*v₀+(a₀-b*c₀)*v) := by
  rw [div_le_div_iff₀ hv₀ hv, ← abs_of_pos hv, ← abs_of_pos hv₀, ← abs_mul, ← abs_mul,
    ← sq_le_sq, ← sub_nonneg]
  simp only [abs_of_pos hv, abs_of_pos hv₀]
  ring_nf

theorem reshuffleDisconnected (b : ℝ) :
    |b| ≤ |2*b-2| ↔ b ≤ 2/3 ∨ 2 ≤ b := by
  rw [← sq_le_sq]
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 3*b-2 by linarith) (show b-2 < 0 by linarith)]
  · rintro (h|h)
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show 3*b-2 ≤ 0 by linarith) (show b-2 ≤ 0 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 3*b-2 by linarith) (show 0 ≤ b-2 by linarith)]

/-- At a slope that zeros the observed moment, every simulated statistic
counts (including ties), so the chapter's plus-one p-value equals one. -/
theorem reshuffleAtIV {I : Type*} [Fintype I] (sim : I → ℝ)
    (a b c v : ℝ) (zeroMoment : a = b*c) (nonneg : ∀ i, 0 ≤ sim i) :
    ((1 + ((Finset.univ.filter (fun i => |a-b*c|/v ≤ sim i)).card : ℝ)) /
      (Fintype.card I + 1) : ℝ) = 1 := by
  classical
  simp [zeroMoment, nonneg, add_comm, show (0 : ℝ) < 1 + Fintype.card I by positivity,
    show (1 : ℝ) + Fintype.card I ≠ 0 by positivity,
    show (Fintype.card I : ℝ) + 1 ≠ 0 by positivity]

end CausalEconometrics.Recentered
