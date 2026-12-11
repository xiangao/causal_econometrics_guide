import Mathlib

namespace CausalEconometrics.Identification

variable {X : Type*} [Fintype X]

/-- Chapter 1, equations 1–4. The two numerators are the population
effect totals in the two arms, expressed per member of the full population. -/
theorem ateMixture (treatedTotal untreatedTotal share : ℝ)
    (ht : 0 < share) (hc : share < 1) :
    treatedTotal + untreatedTotal =
      share * (treatedTotal / share) +
      (1 - share) * (untreatedTotal / (1 - share)) := by
  field_simp [ne_of_gt ht, ne_of_gt (sub_pos.mpr hc)]

open MeasureTheory in
/-- Equation 4 on an arbitrary probability space. Conditional means are the
integrals over the two participation events divided by their probabilities. -/
theorem populationEffectMixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (treated : Set Ω) (meas : MeasurableSet treated)
    (gain : Ω → ℝ) (integrable : Integrable gain μ)
    (ht : 0 < μ.real treated) (hc : μ.real treated < 1) :
    (∫ ω, gain ω ∂μ) =
      μ.real treated * ((∫ ω in treated, gain ω ∂μ) / μ.real treated) +
      (1 - μ.real treated) * ((∫ ω in treatedᶜ, gain ω ∂μ) / μ.real treatedᶜ) := by
  rw [measureReal_compl meas]
  simp only [measureReal_univ_eq_one]
  exact (integral_add_compl meas integrable).symm.trans (ateMixture _ _ _ ht hc)

open MeasureTheory ProbabilityTheory in
/-- Under random assignment the mean of a potential outcome in either arm is
its population mean. Apply this to Y(0) to identify the missing control mean. -/
theorem randomAssignmentArmMeans {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (treated : Set Ω) (meas : MeasurableSet treated)
    (y : Ω → ℝ) (hy : Integrable y μ)
    (independent : IndepFun (treated.indicator (1 : Ω → ℝ)) y μ)
    (ht : 0 < μ.real treated) (hc : 0 < μ.real treatedᶜ) :
    (∫ ω in treated, y ω ∂μ) / μ.real treated = ∫ ω, y ω ∂μ ∧
    (∫ ω in treatedᶜ, y ω ∂μ) / μ.real treatedᶜ = ∫ ω, y ω ∂μ := by
  have prod := independent.integral_mul_of_integrable
    ((integrable_const (1 : ℝ)).indicator meas) hy
  have eq : treated.indicator (1 : Ω → ℝ) * y = treated.indicator y := by
    ext ω
    by_cases h : ω ∈ treated <;> simp [h]
  rw [eq, integral_indicator meas, integral_indicator_one meas] at prod
  have total := integral_add_compl meas hy
  have shares := measureReal_add_measureReal_compl (μ := μ) meas
  rw [measureReal_univ_eq_one] at shares
  constructor
  · exact (div_eq_iff ht.ne').2 (prod.trans (mul_comm _ _))
  · apply (div_eq_iff hc.ne').2
    nlinarith only [total,prod,congrArg (fun p => p * ∫ ω, y ω ∂μ) shares]

/-- Equations 7–10 for finite baseline profiles. The untreated potential-outcome
total in each arm is its mass times its mean. Cross multiplication expresses
mean exchangeability on common support. A profile absent among participants
contributes zero; the comparison group needs support only on participant profiles. -/
theorem attStandardization (pt pc y0t y0c : X → ℝ) (treatedObserved : ℝ)
    (nonneg : ∀ x, 0 ≤ pt x)
    (overlap : ∀ x, 0 < pt x → 0 < pc x)
    (emptyTotal : ∀ x, pt x = 0 → y0t x = 0)
    (exchange : ∀ x, 0 < pt x → y0t x * pc x = pt x * y0c x) :
    treatedObserved - (∑ x, y0t x) / (∑ x, pt x) =
      treatedObserved - (∑ x, pt x * (y0c x / pc x)) / (∑ x, pt x) := by
  have cell (x : X) : y0t x = pt x * (y0c x / pc x) := by
    rcases (nonneg x).eq_or_lt with h | h
    · simp [h.symm, emptyTotal x h.symm]
    · rw [← mul_div_assoc, eq_div_iff (ne_of_gt (overlap x h))]
      exact exchange x h
  simp_rw [cell]

open MeasureTheory in
/-- Equations 7–9 with general measurable covariates. The two measures are
the within-arm population laws. Overlap makes the transported mean independent
of the version of the control regression on control-null profile sets. -/
theorem transportedControlMean {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    (participants controls : Measure Ω) [IsProbabilityMeasure participants]
    [IsProbabilityMeasure controls] (profile : Ω → S) (hx : Measurable profile)
    (y₀ : Ω → ℝ) (fitted reference : S → ℝ) (hm : Measurable reference)
    (overlap : participants.map profile ≪ controls.map profile)
    (version : fitted =ᵐ[controls.map profile] reference)
    (exchange : participants[y₀ | MeasurableSpace.comap profile ‹MeasurableSpace S›]
      =ᵐ[participants] fun ω => reference (profile ω))
    (hy : Integrable y₀ participants) :
    (∫ ω, y₀ ω ∂participants) = ∫ x, fitted x ∂(participants.map profile) := by
  have sub : MeasurableSpace.comap profile ‹MeasurableSpace S› ≤ mΩ := hx.comap_le
  calc
    _ = ∫ ω, (participants[y₀ | MeasurableSpace.comap profile ‹MeasurableSpace S›]) ω ∂participants :=
      by simpa using (setIntegral_condExp sub hy (MeasurableSet.univ)).symm
    _ = ∫ ω, reference (profile ω) ∂participants := integral_congr_ae exchange
    _ = ∫ x, reference x ∂(participants.map profile) :=
      (integral_map hx.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := integral_congr_ae (overlap.ae_eq version).symm

open MeasureTheory in
/-- Standardizing both observed arm regressions over the same target profile
law identifies the mean individual gain, including for continuous covariates. -/
theorem transportedPopulationATE {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (target : Measure Ω) [IsProbabilityMeasure target] (arm : Bool → Measure Ω)
    [∀ d, IsProbabilityMeasure (arm d)] (profile : Ω → S) (hx : Measurable profile)
    (y : Bool → Ω → ℝ) (observed reference : Bool → S → ℝ)
    (hm : ∀ d, Measurable (reference d)) (hy : ∀ d, Integrable (y d) target)
    (overlap : ∀ d, target.map profile ≪ (arm d).map profile)
    (version : ∀ d, observed d =ᵐ[(arm d).map profile] reference d)
    (exchange : ∀ d, target[y d | MeasurableSpace.comap profile ‹MeasurableSpace S›]
      =ᵐ[target] fun ω => reference d (profile ω)) :
    (∫ ω, y true ω - y false ω ∂target) =
      ∫ x, observed true x - observed false x ∂(target.map profile) := by
  have finite (d : Bool) : Integrable (observed d) (target.map profile) := by
    apply Integrable.congr _ ((overlap d).ae_eq (version d)).symm
    apply (integrable_map_measure (hm d).aestronglyMeasurable hx.aemeasurable).2
    exact integrable_condExp.congr (exchange d)
  have mean (d : Bool) := transportedControlMean target (arm d) profile hx (y d)
    (observed d) (reference d) (hm d) (overlap d) (version d) (exchange d) (hy d)
  rw [integral_sub (hy true) (hy false), integral_sub (finite true) (finite false),
    mean true, mean false]

open MeasureTheory in
/-- Standardize each threshold event to recover the entire marginal CDF.
The joint distribution of the two potential outcomes is not an input. -/
theorem transportedOutcomeCDF {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (target arm : Measure Ω) [IsProbabilityMeasure target] [IsProbabilityMeasure arm]
    (profile : Ω → S) (hx : Measurable profile) (y : Ω → ℝ) (hy : Measurable y)
    (observed reference : ℝ → S → ℝ) (hm : ∀ t, Measurable (reference t))
    (overlap : target.map profile ≪ arm.map profile)
    (version : ∀ t, observed t =ᵐ[arm.map profile] reference t)
    (exchange : ∀ t : ℝ, target[({ω | y ω ≤ t} : Set Ω).indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap profile ‹MeasurableSpace S›] =ᵐ[target]
      fun ω => reference t (profile ω)) :
    (fun t : ℝ => target.real {ω | y ω ≤ t}) =
      fun t => ∫ x, observed t x ∂(target.map profile) := by
  funext t
  have event : MeasurableSet {ω | y ω ≤ t} := measurableSet_le hy measurable_const
  rw [← integral_indicator_one event]
  exact transportedControlMean target arm profile hx _ _ _ (hm t) overlap (version t)
    (exchange t) ((integrable_const (1 : ℝ)).indicator event)

/-- Equations 12–13 for finite profiles. Exchangeability identifies each
arm's population outcome total from its observed mean on target support. -/
theorem ateStandardization (mass treated control totalOne totalZero obsOne obsZero : X → ℝ)
    (nonneg : ∀ x, 0 ≤ mass x)
    (support : ∀ x, 0 < mass x → 0 < treated x ∧ 0 < control x)
    (empty : ∀ x, mass x = 0 → totalOne x = 0 ∧ totalZero x = 0)
    (exchange : ∀ x, 0 < mass x →
      totalOne x * treated x = mass x * obsOne x ∧
      totalZero x * control x = mass x * obsZero x) :
    (∑ x, totalOne x) - (∑ x, totalZero x) =
      ∑ x, mass x * (obsOne x / treated x - obsZero x / control x) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (nonneg x).eq_or_lt with h | h
  · simp [h.symm, (empty x h.symm).1, (empty x h.symm).2]
  · rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc]
    exact congrArg₂ (· - ·)
      ((eq_div_iff (ne_of_gt (support x h).1)).2 (exchange x h).1)
      ((eq_div_iff (ne_of_gt (support x h).2)).2 (exchange x h).2)

/-- Equation 11 conditional on nonempty arm sizes. Average the arm
mean over assignments of fixed size k. Every person has the same inclusion
probability k/N. Applying the identity to both arms gives unbiasedness
of their difference for the finite-population average treatment effect. -/
theorem randomizedArmMean {A : Type*} [Fintype A] (prob : A → ℝ)
    (indicator : A → X → ℝ) (potential : X → ℝ) (k : ℝ) (hk : k ≠ 0)
    (inclusion : ∀ x, ∑ a, prob a * indicator a x = k / Fintype.card X) :
    (∑ a, prob a * ((∑ x, indicator a x * potential x) / k)) =
      (∑ x, potential x) / Fintype.card X := by
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, inclusion]
  rw [← Finset.mul_sum]
  field_simp
  rw [mul_comm k, mul_div_mul_right _ _ hk]

/-- Under uniform assignment of k+1 people, count the groups containing
the distinguished person x by removing x and choosing k of the others. -/
theorem completeRandomizationInclusion {I : Type*} [DecidableEq I] (s : Finset I)
    (x : I) (fresh : x ∉ s) (k : ℕ) (fits : k ≤ s.card) :
    let groups := (insert x s).powersetCard (k+1)
    (((groups.filter fun t => x ∈ t).card : ℝ) / groups.card) =
      (k+1 : ℕ) / (s.card+1 : ℝ) := by
  intro groups
  have count : (groups.filter fun t => x ∈ t).card = (s.powersetCard k).card := by
    apply Finset.card_bij (fun t _ => t.erase x)
    · intro t ht
      obtain ⟨hg, hx⟩ := Finset.mem_filter.mp ht
      obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp hg
      apply Finset.mem_powersetCard.mpr
      refine ⟨fun a ha => ?_, by simp [Finset.card_erase_of_mem hx, size]⟩
      exact (Finset.mem_insert.mp (sub (Finset.mem_of_mem_erase ha))).resolve_left
        (Finset.ne_of_mem_erase ha)
    · intro t ht u hu eq
      simpa [Finset.insert_erase (Finset.mem_filter.mp ht).2,
        Finset.insert_erase (Finset.mem_filter.mp hu).2] using congrArg (insert x) eq
    · intro u hu
      obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp hu
      have xu : x ∉ u := fun h => fresh (sub h)
      exact ⟨insert x u, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_insert _ sub, by simp [xu, size]⟩, Finset.mem_insert_self ..⟩,
        Finset.erase_insert xu⟩
  rw [count]
  simp only [groups, Finset.card_powersetCard, Finset.card_insert_of_not_mem fresh]
  have pos := Nat.choose_pos (Nat.succ_le_succ fits)
  apply (div_eq_div_iff (by exact_mod_cast pos.ne') (by positivity)).2
  exact_mod_cast (by simpa [Nat.mul_comm] using Nat.succ_mul_choose_eq s.card k :
    s.card.choose k * (s.card+1) = (k+1) * (s.card+1).choose (k+1))

/-- Independent assignment at a common propensity is uniform over groups
conditional on the number treated. The denominator sums Bernoulli assignment
probabilities over exactly the groups compatible with that count. -/
theorem bernoulliGivenCount {I : Type*} (s : Finset I) (k : ℕ) (p : ℝ)
    (hp : 0 < p) (hq : p < 1) (t : Finset I) (ht : t ∈ s.powersetCard k) :
    let weight := fun u : Finset I => p^u.card * (1-p)^(s.card-u.card)
    weight t / (∑ u ∈ s.powersetCard k, weight u) = 1 / (s.card.choose k : ℝ) := by
  intro weight
  have cell {u} (hu : u ∈ s.powersetCard k) :
      weight u = p^k*(1-p)^(s.card-k) := by simp [weight, (Finset.mem_powersetCard.mp hu).2]
  rw [cell ht, Finset.sum_congr rfl (fun u hu => cell hu)]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have pos := mul_pos (pow_pos hp k) (pow_pos (sub_pos.mpr hq) (s.card-k))
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ) (s.card.choose k : ℝ) pos.ne'

/-- Chapter 1, the participant-weighted assets example (dollars). -/
theorem participantAssets :
    (3 / 4 : ℚ) * 40000 + (1 / 4 : ℚ) * 20000 = 35000 ∧
    (38000 : ℚ) - 35000 = 3000 := by norm_num

end CausalEconometrics.Identification
