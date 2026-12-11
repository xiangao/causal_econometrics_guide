import Mathlib

namespace CausalEconometrics.DoseDiD

/-- Rows index chosen dose, columns index assigned dose. -/
theorem diagonalContrast {D : Type*} (gain : D → D → ℝ) (d e : D) :
    gain d d - gain e e =
      (gain d d - gain d e) + (gain d e - gain e e) := by ring

/-- Finite treated population of dose groups. PT equates untreated changes.
Strong PT equates the treated path for the own-dose group and the population
path under that same intervention. Together they identify the average gain. -/
theorem strongTrends {D : Type*} [Fintype D]
    (w untreatedChange : D → ℝ) (gain : D → D → ℝ) (common : ℝ)
    (mass : ∑ g, w g = 1) (pt : ∀ g, untreatedChange g = common)
    (spt : ∀ d, untreatedChange d + gain d d =
      ∑ g, w g * (untreatedChange g + gain g d)) (d : D) :
    gain d d = ∑ g, w g * gain g d := by
  have h := spt d
  simp_rw [pt, mul_add] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul] at h
  linarith

/-- With exactly two positive dose groups, the own-dose minus population
gap identifies the entire between-group difference in each column. -/
theorem twoGroupDoseSelection (p a b c d : ℝ) (hp : 0 < p) (hq : p < 1) :
    let first := p*a+(1-p)*c
    let second := p*b+(1-p)*d
    (c-a = (first-a)/(1-p) ∧ b-d = (second-d)/p) ∧
    ((first = a ∧ second = d) ↔ (c = a ∧ b = d)) := by
  intro first second
  have f : first-a = (1-p)*(c-a) := by dsimp [first]; ring
  have s : second-d = p*(b-d) := by dsimp [second]; ring
  have q := sub_pos.mpr hq
  refine ⟨⟨(eq_div_iff q.ne').mpr (by linarith only [f]),
    (eq_div_iff hp.ne').mpr (by linarith only [s])⟩,?_⟩
  constructor
  · rintro ⟨u,v⟩
    rw [u,sub_self] at f
    rw [v,sub_self] at s
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left q.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left hp.ne')⟩
  · rintro ⟨u,v⟩
    rw [u,sub_self,mul_zero] at f
    rw [v,sub_self,mul_zero] at s
    exact ⟨sub_eq_zero.mp f,sub_eq_zero.mp s⟩

/-- Book's three-group counterexample: diagonal effects equal column means;
the dose-2 group's response to increasing the dose differs from the diagonal contrast. -/
theorem selectionExample :
    let g : Fin 3 → Fin 3 → ℚ := ![![1,0,0], ![0,2,6], ![2,4,3]]
    (∀ d, g d d = (∑ i, g i d)/3) ∧
      g 1 1 - g 1 0 = 2 ∧ g 1 1 - g 0 0 = 1 := by
  decide +kernel

/-- On the diagonal both coordinates change. The first coordinate indexes
the group and the second indexes the intervention. -/
theorem diagonalSlope (gain : ℝ × ℝ → ℝ) (d : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (smooth : HasFDerivAt gain L (d,d)) :
    HasDerivAt (fun a => gain (a,a)) (L (1,0) + L (0,1)) d := by
  have path := (hasDerivAt_id d).prodMk (hasDerivAt_id d)
  have slope := smooth.comp_hasDerivAt (f := fun a : ℝ => (a,a)) d path
  have add : ((1,1) : ℝ × ℝ) = (1,0)+(0,1) := by norm_num
  rw [add, map_add] at slope
  exact slope

open MeasureTheory

/-- Arbitrary treated dose-group distribution. The strong restriction
equates the own-dose treated path with its population mean. Parallel
untreated trends remove the common untreated change from that equality. -/
theorem populationStrongTrends (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (trend : ℝ → ℝ) (gain : ℝ × ℝ → ℝ) (d common : ℝ)
    (integrableGain : Integrable (fun g => gain (g,d)) μ)
    (pt : ∀ᵐ g ∂μ, trend g = common) (atDose : trend d = common)
    (strong : trend d + gain (d,d) = ∫ g, trend g + gain (g,d) ∂μ) :
    gain (d,d) = ∫ g, gain (g,d) ∂μ := by
  have replaceTrend : (∫ g, trend g + gain (g,d) ∂μ) =
      ∫ g, common + gain (g,d) ∂μ := by
    apply integral_congr_ae
    filter_upwards [pt] with g h
    rw [h]
  rw [atDose, replaceTrend, integral_add (integrable_const _) integrableGain] at strong
  simpa using strong

/-- Overall per-store slope in the Walmart table. Set mass to the
cohort size in observed exposure cells and zero elsewhere. Aggregating
within exposure first uses the exposure's total county count as its weight. -/
theorem exposureAggregation {E G : Type*} [Fintype E] [Fintype G]
    (mass slope : E → G → ℝ) (observed : ∀ e, 0 < ∑ g, mass e g) :
    let count := fun e => ∑ g, mass e g
    let avg := fun e => (∑ g, mass e g*slope e g)/count e
    (∑ e, (count e/(∑ k, count k))*avg e) =
      (∑ e, ∑ g, mass e g*slope e g)/(∑ e, count e) := by
  intro count avg
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [avg, count]
  rw [div_mul_div_comm, mul_comm _ (∑ g, mass e g * slope e g), mul_div_mul_right _ _ (observed e).ne']

/-- Smoothness restriction in the Walmart entry sensitivity analysis.
After k steps from a baseline, departure from the line through the first
two points is at most M times the triangular number k(k-1)/2. -/
theorem trendExtrapolation (u : ℕ → ℝ) (M : ℝ)
    (smooth : ∀ t, |(u (t+2)-u (t+1))-(u (t+1)-u t)| ≤ M) (k : ℕ) :
    |u k-u 0-k*(u 1-u 0)| ≤ M*k*(k-1)/2 := by
  have slope (t : ℕ) : |(u (t+1)-u t)-(u 1-u 0)| ≤ M*t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        _ = |((u (t+2)-u (t+1))-(u (t+1)-u t))+((u (t+1)-u t)-(u 1-u 0))| := by congr 1; ring
        _ ≤ _ := (abs_add_le ..).trans (add_le_add (smooth t) ih)
        _ = _ := by push_cast; ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = |(u k-u 0-k*(u 1-u 0))+((u (k+1)-u k)-(u 1-u 0))| := by congr 1; push_cast; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ih (slope k))
      _ = _ := by push_cast; ring

/-- A constant second difference attains the Chapter 13 smoothness bound
at every horizon, for arbitrary initial level and slope. -/
theorem trendExtrapolationSharp (a b M : ℝ) (hM : 0 ≤ M) :
    let u := fun t : ℕ => a + b * t + M * t * (t - 1 : ℝ) / 2
    (∀ t, |(u (t+2)-u (t+1))-(u (t+1)-u t)| = M) ∧
    (∀ k, |u k-u 0-k*(u 1-u 0)| = M*k*(k-1)/2) := by
  intro u
  constructor
  · intro t
    dsimp [u]
    push_cast
    ring_nf
    simp [abs_of_nonneg hM]
  · intro k
    have eqn : u k-u 0-k*(u 1-u 0) = M*k*(k-1)/2 := by
      dsimp [u]
      push_cast
      ring
    rw [eqn]
    cases k with
    | zero => simp
    | succ k =>
      apply abs_of_nonneg
      push_cast
      simp
      positivity

/-- A common store-count slope loads separately on the first opening and
the number of additional stores when their increments differ. -/
theorem storeSlopeLoadings {I : Type*} [Fintype I] (r first extra : I → ℝ)
    (a b : ℝ) (hn : (∑ i, r i*(first i + extra i)) ≠ 0) :
    let den := ∑ i, r i*(first i + extra i)
    let share := (∑ i, r i*first i)/den
    (∑ i, r i*(a*first i + b*extra i))/den = share*a + (1-share)*b := by
  intro den share
  have expand (i) : r i*(a*first i+b*extra i) =
      (r i*first i)*a + (r i*extra i)*b := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul]
  dsimp [share, den]
  field_simp [hn]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring <;> simp

/-- A positive-dose intercept permits a jump at zero but cannot absorb
quadratic curvature. Equal-mass treated doses 1, 2, 3 have gains d². -/
theorem positiveDoseInterceptLoss (intercept slope : ℝ) :
    (1-intercept-slope)^2 + (4-intercept-2*slope)^2 + (9-intercept-3*slope)^2 =
      2/3 + 3*(intercept + 2*slope - 14/3)^2 + 2*(slope-4)^2 := by
  ring

/-- Equation dc-reg within a finite treatment-path stratum at a fixed
date. Limited selection equates each conditional mean slope with its
cohort mean. The mean unit effect may depend on the entire path. -/
theorem limitedSelectionRegression {I J : Type*} [Fintype I] [Fintype J]
    (p unit noise : I → ℝ) (slope : I → J → ℝ) (dose cohort : J → ℝ)
    (period : ℝ) (mass : ∑ i, p i = 1)
    (meanNoise : ∑ i, p i * noise i = 0)
    (limited : ∀ j, ∑ i, p i * slope i j = cohort j) :
    (∑ i, p i * (period + unit i + noise i + ∑ j, dose j * slope i j)) =
      period + (∑ i, p i * unit i) + ∑ j, dose j * cohort j := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, mass, one_mul, meanNoise, add_zero]
  congr 1
  simp_rw [Finset.mul_sum, mul_left_comm (p _) (dose _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, limited]

/-- With the untreated trend removed and zero effect at zero, a linear dose
score averages gain per unit with weights proportional to mass times dose squared. -/
theorem linearDoseProjection {I : Type*} [Fintype I]
    (mass dose perUnit : I → ℝ) (slope : ℝ)
    (rank : (∑ i, mass i * dose i^2) ≠ 0) :
    (∑ i, mass i * dose i * (dose i * perUnit i - dose i * slope)) = 0 ↔
      slope = (∑ i, mass i * dose i^2 * perUnit i)/(∑ i, mass i * dose i^2) := by
  have expand (i) : mass i * dose i * (dose i * perUnit i - dose i * slope) =
      mass i * dose i^2 * perUnit i - slope * (mass i * dose i^2) := by ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero, eq_div_iff rank, eq_comm]

/-- A dose built from successive openings has one loading per opening.
Summing the loadings reproduces the slope on the dose itself. -/
theorem marginalOpeningWeights {I K : Type*} [Fintype I] [Fintype K]
    (r count : I → ℝ) (opened : I → K → ℝ) (increment : K → ℝ)
    (dose : ∀ i, ∑ k, opened i k = count i) (nonzero : ∑ i, r i * count i ≠ 0) :
    let den := ∑ i, r i * count i
    let w := fun k => (∑ i, r i * opened i k) / den
    (∑ k, w k) = 1 ∧
      (∑ i, r i * ∑ k, opened i k * increment k) / den = ∑ k, w k * increment k := by
  intro den w
  constructor
  · dsimp only [w]
    rw [← Finset.sum_div,Finset.sum_comm]
    simp_rw [← Finset.mul_sum,dose]
    exact div_self nonzero
  · dsimp only [w]
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,Finset.sum_div,mul_div_right_comm]
    simp_rw [Finset.sum_div,mul_div_right_comm]

end CausalEconometrics.DoseDiD
