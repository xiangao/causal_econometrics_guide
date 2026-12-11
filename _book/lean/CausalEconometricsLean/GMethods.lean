import Mathlib

namespace CausalEconometrics.GMethods

/-- For any finite collection of histories and any finite number of decision
times, undoing the assignment probabilities recovers the regime integral.
The numerator of stabilized weights is constant along a fixed static regimen.
Positivity is needed only for histories with nonzero regime mass. -/
theorem regimeWeighting {H T : Type*} [Fintype H] [Fintype T]
    (mass outcome : H → ℝ) (assign : H → T → ℝ) (stabilizer : ℝ)
    (support : ∀ h, mass h ≠ 0 → ∀ t, assign h t ≠ 0) :
    (∑ h, (mass h * ∏ t, assign h t) *
        (stabilizer / ∏ t, assign h t) * outcome h) =
      stabilizer * ∑ h, mass h * outcome h := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hz : mass h = 0
  · simp [hz]
  · have hp : (∏ t, assign h t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => support h hz t)
    field_simp [hp]
    ring

/-- Paired potential outcomes share baseline and structural disturbances
across interventions. L1 changes by one when the first treatment changes. -/
noncomputable def outcome (l u e a b : ℝ) : ℝ :=
  a/2 + b/2 + (l/2 + a + u)/2 + l/2 + e

theorem regimeContrast (l u e a b a' b' : ℝ) :
    outcome l u e a b - outcome l u e a' b' = (a-a') + (b-b')/2 := by
  unfold outcome
  ring

/-- Chapter 18's outcome rescaling. An affine change of units shifts
each normalized regimen mean. Only the scale factor enters the contrast. -/
theorem rescaledRegimeContrast {H : Type*} [Fintype H]
    (p q y z : H → ℝ) (offset scale : ℝ)
    (hp : ∑ h, p h = 1) (hq : ∑ h, q h = 1) :
    (∑ h, p h * (offset + scale*y h)) - (∑ h, q h * (offset + scale*z h)) =
    scale * ((∑ h, p h*y h) - ∑ h, q h*z h) := by
  have mean (w v : H → ℝ) (hw : ∑ h, w h = 1) :
      (∑ h, w h * (offset + scale*v h)) = offset + scale * ∑ h, w h*v h := by
    simp_rw [mul_add, show ∀ h, w h * (scale*v h) = scale*(w h*v h) by intro h; ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul]
  rw [mean p y hp, mean q z hq]
  ring

/-- One coefficient in a weighted logistic targeting regression with fixed
offsets. The response may be a fractional pseudo-outcome. -/
theorem targetingScore {I : Type*} [Fintype I] (w y off h : I → ℝ) (e : ℝ) :
    HasDerivAt (fun t => ∑ i, w i * (y i*(off i+t*h i) -
      Real.log (1+Real.exp (off i+t*h i))))
      (∑ i, w i * h i * (y i -
        Real.exp (off i+e*h i)/(1+Real.exp (off i+e*h i)))) e := by
  apply HasDerivAt.sum
  intro i _
  have lin : HasDerivAt (fun t : ℝ => off i+t*h i) (h i) e := by
    simpa using ((hasDerivAt_id e).mul_const (h i)).const_add (off i)
  have nz : 1 + Real.exp (off i+e*h i) ≠ 0 := by positivity
  convert (((lin.const_mul (y i)).sub ((lin.exp.const_add 1).log nz)).const_mul (w i)) using 1
  ring

/-- At a fixed baseline and regimen, p is the law of the intermediate
covariate and y is the final conditional outcome mean. r and s are true
over working treatment probabilities (first and second decision). The
two correction terms are the population weighted residuals. -/
theorem longitudinalBias {L : Type*} [Fintype L] (p y q s : L → ℝ) (b r : ℝ) :
    b + r*((∑ l, p l*q l)-b) + r*(∑ l, p l*s l*(y l-q l)) -
      (∑ l, p l*y l) =
    (1-r)*(b-(∑ l, p l*y l)) + r*(∑ l, p l*(1-s l)*(q l-y l)) := by
  have combine : (∑ l, p l*(1-s l)*(q l-y l)) =
      (∑ l, p l*q l) - (∑ l, p l*y l) + ∑ l, p l*s l*(y l-q l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [combine]
  ring

/-- When the population targeting equations hold, either both correct
regressions or both correct treatment mechanisms identify the plug-in mean. -/
theorem longitudinalDoubleRobust {L : Type*} [Fintype L] (p y q s : L → ℝ) (b r : ℝ)
    (targeted : r*((∑ l, p l*q l)-b) + r*(∑ l, p l*s l*(y l-q l)) = 0)
    (correct : (b = ∑ l, p l*y l) ∧ q = y ∨ r = 1 ∧ ∀ l, s l = 1) :
    b = ∑ l, p l*y l := by
  have bias := longitudinalBias p y q s b r
  rcases correct with ⟨hb, _⟩ | ⟨hr, hs⟩
  · exact hb
  · simp [hr, hs] at bias targeted
    linarith

open MeasureTheory

/-- Population targeting averaged over an arbitrary baseline distribution.
The two decisions may satisfy different correctness conditions. -/
theorem marginalDoubleRobust {X L : Type*} [MeasurableSpace X] [Fintype L]
    (μ : Measure X) (p y q s : X → L → ℝ) (b r : X → ℝ)
    (ib : Integrable b μ) (iy : Integrable (fun x => ∑ l, p x l*y x l) μ)
    (targeted : (∫ x, r x*((∑ l, p x l*q x l)-b x) +
      r x*(∑ l, p x l*s x l*(y x l-q x l)) ∂μ) = 0)
    (correct : ∀ᵐ x ∂μ, (r x = 1 ∨ b x = ∑ l, p x l*y x l) ∧
      (∀ l, s x l = 1 ∨ q x l = y x l)) :
    (∫ x, b x ∂μ) = ∫ x, ∑ l, p x l*y x l ∂μ := by
  have eq := integral_congr_ae (μ := μ) (f := fun x =>
    r x*((∑ l, p x l*q x l)-b x) + r x*(∑ l, p x l*s x l*(y x l-q x l)))
    (g := fun x => (∑ l, p x l*y x l) - b x) (by
      filter_upwards [correct] with x hx
      have first : (1-r x)*(b x-(∑ l, p x l*y x l)) = 0 := by
        rcases hx.1 with h | h <;> simp [h]
      have second : ∑ l, p x l*(1-s x l)*(q x l-y x l) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        rcases hx.2 l with h | h <;> simp [h]
      have bias := longitudinalBias (p x) (y x) (q x) (s x) (b x) (r x)
      rw [first, second] at bias
      linarith)
  rw [targeted, integral_sub iy ib] at eq
  linarith

/-- Two-decision population targeting with conditional law K of the
intermediate covariate under the first intervention. Correctness at the
second decision is needed only almost everywhere under that law. -/
theorem kernelDoubleRobust {X L : Type*} [MeasurableSpace X] [MeasurableSpace L]
    (μ : Measure X) (K : ProbabilityTheory.Kernel X L) (y q s : X → L → ℝ) (b r : X → ℝ)
    (ib : Integrable b μ) (iy : Integrable (fun x => ∫ l, y x l ∂K x) μ)
    (moments : ∀ᵐ x ∂μ, Integrable (y x) (K x) ∧ Integrable (q x) (K x))
    (targeted : (∫ x, r x*((∫ l, q x l ∂K x)-b x) +
      r x*(∫ l, s x l*(y x l-q x l) ∂K x) ∂μ) = 0)
    (correct : ∀ᵐ x ∂μ, (r x = 1 ∨ b x = ∫ l, y x l ∂K x) ∧
      (∀ᵐ l ∂K x, s x l = 1 ∨ q x l = y x l)) :
    (∫ x, b x ∂μ) = ∫ x, ∫ l, y x l ∂K x ∂μ := by
  have eq := integral_congr_ae (μ := μ) (f := fun x =>
    r x*((∫ l, q x l ∂K x)-b x) + r x*(∫ l, s x l*(y x l-q x l) ∂K x))
    (g := fun x => (∫ l, y x l ∂K x) - b x) (by
      filter_upwards [correct, moments] with x hx integrable
      have inner : (∫ l, s x l*(y x l-q x l) ∂K x) = ∫ l, y x l-q x l ∂K x := by
        apply integral_congr_ae
        filter_upwards [hx.2] with l hl
        rcases hl with h | h <;> simp [h]
      rw [inner, integral_sub integrable.1 integrable.2]
      rcases hx.1 with h | h <;> rw [h] <;> ring)
  rw [targeted, integral_sub iy ib] at eq
  linarith

/-- Chapter 18 caps the stabilized weight. Within a fixed regimen,
multiplying the capped weight by the observed history probability leaves
the smaller of the stabilizer and the cap times the assignment probability. -/
theorem cappedHistoryMass (mass prob stabilizer cap : ℝ) (hp : 0 < prob) :
    mass * prob * min (stabilizer/prob) cap =
      mass * min stabilizer (cap * prob) := by
  rw [mul_assoc, mul_comm prob, min_mul_of_nonneg _ _ hp.le, div_mul_cancel₀ _ hp.ne']

/-- The shift in a normalized fixed-regimen mean from capping is driven by
the mean-centered outcomes in the mass removed by the cap. -/
theorem cappedMeanShift {H : Type*} [Fintype H] (w capped y : H → ℝ) (avg : ℝ)
    (center : ∑ h, w h * (y h - avg) = 0) (positive : 0 < ∑ h, capped h) :
    (∑ h, capped h * y h)/(∑ h, capped h) - avg =
      -(∑ h, (w h - capped h) * (y h - avg))/(∑ h, capped h) := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, center, zero_sub, neg_neg]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [positive.ne']

/-- Reweighting an additive marginal structural regression. h is a
linear combination of design columns chosen to extract the desired
coefficient contrast from the capped weighted design. Orthogonality
for that same h follows from each fit's normal equations. -/
theorem reweightedContrast {I : Type*} [Fintype I]
    (old new h y fitOld fitNew : I → ℝ) (change : ℝ)
    (extract : ∑ i, new i*h i*(fitNew i-fitOld i) = change)
    (normalOld : ∑ i, old i*h i*(y i-fitOld i) = 0)
    (normalNew : ∑ i, new i*h i*(y i-fitNew i) = 0) :
    change = ∑ i, (new i-old i)*h i*(y i-fitOld i) := by
  have split (i) : (new i-old i)*h i*(y i-fitOld i) =
      new i*h i*(fitNew i-fitOld i) + new i*h i*(y i-fitNew i) -
      old i*h i*(y i-fitOld i) := by ring
  simp only [split, Finset.sum_sub_distrib, Finset.sum_add_distrib, extract,
    normalOld, normalNew, add_zero, sub_zero]

/-- Conditional on the baseline and intermediate shock, average over
the second Bernoulli decision under its natural logistic mechanism. -/
theorem naturalSecondDecision (l u : ℝ) :
    let middle := l / 2 + u
    let uptake := fun x : ℝ => 1 / (1 + Real.exp (1/2 - 4*x/5))
    let response := fun a : ℝ =>
      a/2 + uptake (middle+a)/2 + (middle+a)/2 + l/2
    response 1 - response 0 = 1 + (uptake (middle+1) - uptake middle)/2 ∧
      1 < response 1 - response 0 := by
  dsimp only
  have order : Real.exp (1/2 - 4*(l/2+u+1)/5) < Real.exp (1/2 - 4*(l/2+u+0)/5) :=
    Real.exp_lt_exp.mpr (by linarith)
  have increase := one_div_lt_one_div_of_lt
    (show 0 < 1 + Real.exp (1/2 - 4*(l/2+u+1)/5) by positivity)
    (add_lt_add_left order 1)
  constructor
  · simp only [add_zero]; ring
  · linarith

/-- In a two-decision additive MSM, the weighted normal equations determine
the discrepancy from the saturated always-versus-never contrast. -/
theorem additiveMSMContrast (w₀ w₁ w₂ w₃ m₀ m₁ m₂ m₃ a b c : ℝ)
    (p₀ : 0 < w₀) (p₁ : 0 < w₁) (p₂ : 0 < w₂) (p₃ : 0 < w₃) :
    let r₀ := w₀*(m₀-a)
    let r₁ := w₁*(m₁-a-b)
    let r₂ := w₂*(m₂-a-c)
    let r₃ := w₃*(m₃-a-b-c)
    r₀+r₁+r₂+r₃ = 0 → r₁+r₃ = 0 → r₂+r₃ = 0 →
    (b+c)-(m₃-m₀) = (m₃-m₁-m₂+m₀) *
      ((1/w₀-1/w₃)/(1/w₀+1/w₁+1/w₂+1/w₃)) := by
  intro r₀ r₁ r₂ r₃ intercept first second
  have eq₀ : m₀-a = r₃/w₀ := (eq_div_iff p₀.ne').mpr (by
    calc (m₀-a)*w₀ = r₀ := by dsimp [r₀]; ring
         _ = r₃ := by linarith)
  have eq₁ : m₁-a-b = -r₃/w₁ := (eq_div_iff p₁.ne').mpr (by
    calc (m₁-a-b)*w₁ = r₁ := by dsimp [r₁]; ring
         _ = -r₃ := by linarith)
  have eq₂ : m₂-a-c = -r₃/w₂ := (eq_div_iff p₂.ne').mpr (by
    calc (m₂-a-c)*w₂ = r₂ := by dsimp [r₂]; ring
         _ = -r₃ := by linarith)
  have eq₃ : m₃-a-b-c = r₃/w₃ := (eq_div_iff p₃.ne').mpr (by dsimp [r₃]; ring)
  have den : 0 < 1/w₀+1/w₁+1/w₂+1/w₃ := by positivity
  have gap : b+c-(m₃-m₀) = r₃*(1/w₀-1/w₃) := by linear_combination (norm := ring_nf) eq₀ - eq₃
  have interaction : m₃-m₁-m₂+m₀ = r₃*(1/w₀+1/w₁+1/w₂+1/w₃) := by linear_combination (norm := ring_nf) eq₀ - eq₁ - eq₂ + eq₃
  rw [gap,interaction]
  field_simp [den.ne']
  ring

/-- At a fixed past treatment history, uncapped stabilized weights give the
same treated fraction in every positive-mass covariate subgroup. -/
theorem stabilizedSubgroupBalance {H : Type*} (group : Finset H)
    (mass propensity : H → ℝ) (q : ℝ)
    (overlap : ∀ h ∈ group, 0 < propensity h ∧ propensity h < 1)
    (positiveMass : 0 < ∑ h ∈ group, mass h) :
    let treated := ∑ h ∈ group, mass h * propensity h * (q / propensity h)
    let untreated := ∑ h ∈ group, mass h * (1-propensity h) * ((1-q)/(1-propensity h))
    treated / (treated + untreated) = q := by
  have cancel (p n : H → ℝ) (a : ℝ) (hp : ∀ h ∈ group, p h ≠ 0) :
      (∑ h ∈ group, n h * p h * (a / p h)) = (∑ h ∈ group, n h) * a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    field_simp [hp h hh]
    ring
  dsimp only
  rw [cancel propensity mass q (fun h hh => (overlap h hh).1.ne'),
      cancel (fun h => 1-propensity h) mass (1-q) (fun h hh => sub_ne_zero.mpr (overlap h hh).2.ne')]
  rw [← mul_add]
  simp [positiveMass.ne']

end CausalEconometrics.GMethods
