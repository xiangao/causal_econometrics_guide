import Mathlib
import CausalEconometricsLean.Matching

namespace CausalEconometrics.DifferenceInDifferences

/-- Equations 2–8, in group means. The discrepancy of the observed
two-by-two contrast from ATT separates the untreated-trend gap from the
baseline anticipation effect. -/
theorem didGap (t0 t1 c0 c1 anticip att : ℝ) :
    ((t1+att)-(t0+anticip)-(c1-c0)) - att =
      ((t1-t0)-(c1-c0))-anticip := by ring

theorem didIdentifies (t0 t1 c0 c1 anticip att : ℝ)
    (parallel : t1-t0 = c1-c0) (noAnticipation : anticip = 0) :
    (t1+att)-(t0+anticip)-(c1-c0) = att := by
  linarith [didGap t0 t1 c0 c1 anticip att]

/-- Compare repeated cross-sections to a target that holds each group's
baseline subgroup shares fixed. Post-period selection reweights both groups. -/
theorem repeatedCrossSectionGap (p₀ p₁ q₀ q₁ tA tB cA cB preT preC att : ℝ)
    (identifies : (p₀*tA+(1-p₀)*tB-preT) - (q₀*cA+(1-q₀)*cB-preC) = att) :
    ((p₁*tA+(1-p₁)*tB-preT) - (q₁*cA+(1-q₁)*cB-preC)) - att =
      (p₁-p₀)*(tA-tB) - (q₁-q₀)*(cA-cB) := by
  rw [← identifies]
  ring

/-- Staggered adoption. The early group is treated in both periods,
and the late group starts treatment in the second period. -/
theorem alreadyTreatedContrast (late0 late1 early0 early1 lateATT earlyATT0 earlyATT1 : ℝ)
    (parallel : late1-late0 = early1-early0) :
    ((late1+lateATT)-late0)-((early1+earlyATT1)-(early0+earlyATT0)) =
      lateATT-(earlyATT1-earlyATT0) := by linarith

/-- With multiplicative untreated parallel trends on positive means, the
untreated post mean in the adopting group is its pre mean times the control
growth factor. Subtracting this counterfactual gives the ATT in levels. -/
theorem multiplicativeCounterfactual (t0 t1 c0 c1 observed : ℝ)
    (hc : 0 < c0) (parallel : t1*c0 = c1*t0) :
    observed-t1 = observed-t0*(c1/c0) := by
  have h := (eq_div_iff (ne_of_gt hc)).2 parallel
  rw [h]
  ring

/-- Frisch-Waugh score in a panel with unit and time fixed effects.
The residualized treatment annihilates each unit and time intercept.
Under additive untreated means only the treated-cell effects remain. -/
theorem twfeEffects {G T : Type*} [Fintype G] [Fintype T]
    (r d eff : G → T → ℝ) (unit : G → ℝ) (time : T → ℝ)
    (rows : ∀ g, ∑ t, r g t = 0) (cols : ∀ t, ∑ g, r g t = 0)
    (rank : (∑ g, ∑ t, r g t*d g t) ≠ 0) (b : ℝ) :
    (∑ g, ∑ t, r g t*(unit g + time t + d g t*eff g t - b*d g t)) = 0 ↔
      b = (∑ g, ∑ t, r g t*d g t*eff g t)/(∑ g, ∑ t, r g t*d g t) := by
  have u : (∑ g, ∑ t, r g t*unit g) = 0 := by simp_rw [← Finset.sum_mul, rows]; simp
  have v : (∑ g, ∑ t, r g t*time t) = 0 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, cols]; simp
  simp_rw [mul_sub, mul_add, ← mul_assoc (r _ _) (d _ _) _, mul_left_comm (r _ _) b,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [u, v, zero_add, zero_add, sub_eq_zero, eq_div_iff rank, eq_comm]

/-- Equal cohorts observed for three periods, with adoption in periods
two and three. The numerator and denominator use the difference of the
two cohort rows after demeaning their treatment difference over time. -/
theorem staggeredThreePeriods (earlyMid earlyLast lateLast : ℝ) :
    ((2/3)*earlyMid - (1/3)*(earlyLast-lateLast)) / (2/3) =
      earlyMid - (earlyLast-lateLast)/2 := by ring

/-- Two adoption cohorts in a balanced panel. After differencing cohorts
the treatment gap is zero before either adopts, one between adoptions,
and zero afterward. Demeaning this gap gives the TWFE score. The outcome
gaps are block means; a,b,c count periods in the three blocks. -/
theorem twoCohortBacon (a b c pre mid post : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let share := b/(a+b+c)
    (a*(-share)*pre + b*(1-share)*mid + c*(-share)*post)/(b*(1-share)) =
      a/(a+c)*(mid-pre) + c/(a+c)*(mid-post) ∧
    0 < a/(a+c) ∧ 0 < c/(a+c) ∧ a/(a+c)+c/(a+c) = 1 := by
  dsimp only
  have total : 0 < a+b+c := by positivity
  have other : 0 < a+c := by positivity
  have centered : 1-b/(a+b+c) = (a+c)/(a+b+c) := by
    field_simp; ring
  rw [centered]
  refine ⟨?_, div_pos ha other, div_pos hc other, ?_⟩
  · field_simp [total.ne', other.ne', hb.ne']
    <;> ring
  · rw [← add_div, div_self other.ne']

/-- Pairwise difference representation of the cohort covariance at one
date. Cohort weights are population shares. -/
theorem pairCrossProduct {G : Type*} [Fintype G] (w x y : G → ℝ)
    (mass : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*(x i-x j)*(y i-y j)) =
    2*((∑ i, w i*(x i*y i)) - (∑ i, w i*x i)*(∑ i, w i*y i)) := by
  have term (i j : G) : w i*w j*(x i-x j)*(y i-y j) =
      (w i*(x i*y i))*w j - (w i*x i)*(w j*y j) -
      (w i*y i)*(w j*x j) + w i*(w j*(x j*y j)) := by ring
  simp_rw [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mass, mul_one, ← Finset.sum_mul]
  rw [mass, one_mul]
  ring

/-- After removing each cohort's time mean, the TWFE numerator and
denominator are sums of within-date cohort covariances. Both equal half
their ordered cohort-pair cross-products, so their ratios coincide. -/
theorem pooledPairSlope {G T : Type*} [Fintype G] [Fintype T]
    (w : G → ℝ) (x y : T → G → ℝ) (mass : ∑ i, w i = 1) :
    let cross := fun (a b : T → G → ℝ) => ∑ t,
      ((∑ i, w i*(a t i*b t i)) - (∑ i, w i*a t i)*(∑ i, w i*b t i))
    let pairs := fun (a b : T → G → ℝ) => ∑ t, ∑ i, ∑ j,
      w i*w j*(a t i-a t j)*(b t i-b t j)
    cross x y / cross x x = pairs x y / pairs x x := by
  dsimp only
  simp_rw [pairCrossProduct w _ _ mass, ← Finset.mul_sum]
  ring_nf

/-- For zero-indexed adoption dates e ≤ l ≤ n, date n denotes never
treated in the observed window. The pair score gives raw comparison
masses proportional to (l-e)*e and (l-e)*(n-l). This includes empty
blocks because their outcome means always have zero coefficients. -/
theorem adoptionDateMass (e l n : ℕ) (order : e ≤ l) (stop : l ≤ n)
    (hn : n ≠ 0) (pre mid post : ℝ) :
    let a : ℝ := e
    let b : ℝ := ((l-e : ℕ) : ℝ)
    let c : ℝ := ((n-l : ℕ) : ℝ)
    let s := b/n
    a*(-s)*pre + b*(1-s)*mid + c*(-s)*post =
      (b*a*(mid-pre) + b*c*(mid-post))/n ∧
    a*(-s)^2 + b*(1-s)^2 + c*(-s)^2 = (b*a+b*c)/n := by
  dsimp only
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Nat.cast_sub order, Nat.cast_sub stop]
  constructor <;> field_simp [hn'] <;> ring

/-- Normalizing all raw comparison masses together gives nonnegative
weights summing to one and preserves the pooled numerator/denominator. -/
theorem normalizedComparisonWeights {I : Type*} [Fintype I]
    (mass contrast : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i)
    (positive : 0 < ∑ i, mass i) :
    (∀ i, 0 ≤ mass i/(∑ j, mass j)) ∧
    (∑ i, mass i/(∑ j, mass j)) = 1 ∧
    (∑ i, mass i*contrast i)/(∑ i, mass i) =
      ∑ i, (mass i/(∑ j, mass j))*contrast i := by
  refine ⟨fun i => div_nonneg (nonneg i) positive.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self positive.ne']
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-- Sum the centered treatment gap times the observed outcome gap over
raw dates. The indicator is one exactly between the two adoption dates. -/
theorem rawDateBlocks (e l n : ℕ) (hel : e ≤ l) (hln : l ≤ n)
    (share : ℝ) (gap : ℕ → ℝ) :
    (∑ t ∈ Finset.range n, ((if e ≤ t ∧ t < l then (1:ℝ) else 0)-share)*gap t) =
      (-share)*(∑ t ∈ Finset.range e, gap t) +
      (1-share)*(∑ t ∈ Finset.Ico e l, gap t) +
      (-share)*(∑ t ∈ Finset.Ico l n, gap t) := by
  rw [← Finset.sum_range_add_sum_Ico _ hln, ← Finset.sum_range_add_sum_Ico _ hel]
  simp only [Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      simp [Nat.not_le.mpr (Finset.mem_range.mp ht)]
    · apply Finset.sum_congr rfl
      intro t ht
      simp [Finset.mem_Ico.mp ht]
  · apply Finset.sum_congr rfl
    intro t ht
    simp [Nat.not_lt.mpr (Finset.mem_Ico.mp ht).1]

/-- The numerator from raw period outcomes, expressed as the two dated
comparisons. Empty blocks use the real division convention 0/0 = 0 and
carry zero weight. -/
theorem datedComparisons (e l n : ℕ) (hel : e ≤ l) (hln : l ≤ n)
    (hn : n ≠ 0) (gap : ℕ → ℝ) :
    let a := Finset.range e
    let b := Finset.Ico e l
    let c := Finset.Ico l n
    let avg := fun (s : Finset ℕ) => (∑ t ∈ s, gap t)/(s.card : ℝ)
    let share := (b.card : ℝ)/n
    (∑ t ∈ Finset.range n, ((if e ≤ t ∧ t < l then (1:ℝ) else 0)-share)*gap t) =
      (b.card*a.card*(avg b-avg a) + b.card*c.card*(avg b-avg c))/(n:ℝ) := by
  have recover (s : Finset ℕ) : (s.card : ℝ)*((∑ t ∈ s, gap t)/(s.card : ℝ)) =
      ∑ t ∈ s, gap t := by
    by_cases h : s = ∅
    · simp [h]
    · field_simp [Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))]
  dsimp only
  rw [rawDateBlocks e l n hel hln]
  have h := (adoptionDateMass e l n hel hln hn
    ((∑ t ∈ Finset.range e, gap t)/e)
    ((∑ t ∈ Finset.Ico e l, gap t)/((l-e : ℕ):ℝ))
    ((∑ t ∈ Finset.Ico l n, gap t)/((n-l : ℕ):ℝ))).1
  have ra := recover (Finset.range e)
  have rb := recover (Finset.Ico e l)
  have rc := recover (Finset.Ico l n)
  simp only [Finset.card_range, Nat.card_Ico] at ra rb rc ⊢
  rw [← h]
  linear_combination
    -((l-e : ℕ):ℝ)/(n:ℝ) * ra.symm +
    (1-((l-e : ℕ):ℝ)/(n:ℝ)) * rb.symm -
    ((l-e : ℕ):ℝ)/(n:ℝ) * rc.symm

/-- For cohort-time observations after removing cohort time means, the
slope equation with time intercepts is equivalent to the pooled pair
slope whenever residual treatment variation is nonzero. -/
theorem normalEquationPairSlope {G T : Type*} [Fintype G] [Fintype T]
    (w : G → ℝ) (x y : T → G → ℝ) (mass : ∑ i, w i = 1) (b : ℝ) :
    let r := fun t i => x t i - ∑ j, w j*x t j
    let pairs := fun (z : T → G → ℝ) => ∑ t, ∑ i, ∑ j,
      w i*w j*(x t i-x t j)*(z t i-z t j)
    (∑ t, ∑ i, w i*r t i*x t i) ≠ 0 →
      ((∑ t, ∑ i, w i*r t i*(y t i-b*x t i)) = 0 ↔ b = pairs y/pairs x) := by
  intro r pairs rank
  have expand (z : T → G → ℝ) : (∑ t, ∑ i, w i*r t i*z t i) =
      ∑ t, ((∑ i, w i*(x t i*z t i))-(∑ i, w i*x t i)*(∑ i, w i*z t i)) := by
    apply Finset.sum_congr rfl
    intro t _
    have term (i : G) : w i*r t i*z t i = w i*(x t i*z t i) -
        (∑ j, w j*x t j)*(w i*z t i) := by dsimp [r]; ring
    simp_rw [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ratio : (∑ t, ∑ i, w i*r t i*y t i)/(∑ t, ∑ i, w i*r t i*x t i) =
      pairs y/pairs x := by
    rw [expand y, expand x]
    exact pooledPairSlope w x y mass
  rw [← ratio, eq_div_iff rank]
  have term (t : T) (i : G) : w i*r t i*(y t i-b*x t i) =
      w i*r t i*y t i - b*(w i*r t i*x t i) := by ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_eq_zero, eq_comm]

/-- Time-demeaned treatment path for adoption at date k, with n denoting
never treated during observation. -/
noncomputable def adoptionPath (n k t : ℕ) : ℝ :=
  (if k ≤ t then 1 else 0) - ((n-k : ℕ):ℝ)/n

noncomputable def blockComparison (n e l : ℕ) (gap : ℕ → ℝ) : ℝ :=
  let a := Finset.range e
  let b := Finset.Ico e l
  let c := Finset.Ico l n
  let avg := fun (s : Finset ℕ) => (∑ t ∈ s, gap t)/(s.card : ℝ)
  (b.card*a.card*(avg b-avg a) + b.card*c.card*(avg b-avg c))/(n:ℝ)

theorem orderedPathComparison (e l n : ℕ) (hel : e ≤ l) (hln : l ≤ n)
    (hn : n ≠ 0) (gap : ℕ → ℝ) :
    (∑ t ∈ Finset.range n, (adoptionPath n e t-adoptionPath n l t)*gap t) =
      blockComparison n e l gap := by
  apply Eq.trans _ (datedComparisons e l n hel hln hn gap)
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  simp only [adoptionPath, Nat.card_Ico, Nat.cast_sub hel, Nat.cast_sub hln,
    Nat.cast_sub (hel.trans hln)]
  by_cases h : l ≤ t
  · simp [h, hel.trans h, Nat.not_lt.mpr h]; ring
  · by_cases k : e ≤ t <;> simp [h, k, Nat.lt_of_not_ge h] <;> ring

noncomputable def pairComparison (n i j : ℕ) (gap : ℕ → ℝ) : ℝ :=
  if i ≤ j then blockComparison n i j gap else blockComparison n j i (fun t => -gap t)

theorem pathComparison (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hn : n ≠ 0)
    (gap : ℕ → ℝ) :
    (∑ t ∈ Finset.range n, (adoptionPath n i t-adoptionPath n j t)*gap t) =
      pairComparison n i j gap := by
  unfold pairComparison
  split_ifs with h
  · exact orderedPathComparison i j n h hj hn gap
  · rw [← orderedPathComparison j i n (le_of_not_ge h) hi hn]
    apply Finset.sum_congr rfl
    intro t _
    ring

/-- The slope normal equation on within-cohort transformed observations,
with every cohort-pair cross-product evaluated by its dated comparisons. -/
theorem datedPanelSlope {G : Type*} [Fintype G] (n : ℕ) (hn : n ≠ 0)
    (k : G → ℕ) (dates : ∀ i, k i ≤ n) (w : G → ℝ) (mass : ∑ i, w i = 1)
    (y : ℕ → G → ℝ) (b : ℝ) :
    let x := fun t i => adoptionPath n (k i) t
    let r := fun t i => x t i - ∑ j, w j*x t j
    let blocks := fun (z : ℕ → G → ℝ) => ∑ i, ∑ j, w i*w j*
      pairComparison n (k i) (k j) (fun t => z t i-z t j)
    (∑ t : Fin n, ∑ i, w i*r t i*x t i) ≠ 0 →
    ((∑ t : Fin n, ∑ i, w i*r t i*(y t i-b*x t i)) = 0 ↔ b = blocks y/blocks x) := by
  intro x r blocks rank
  have pool (z : ℕ → G → ℝ) :
      (∑ t : Fin n, ∑ i, ∑ j, w i*w j*(x t i-x t j)*(z t i-z t j)) = blocks z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_assoc (w i*w j), ← Finset.mul_sum]
    congr 1
    rw [← pathComparison n (k i) (k j) (dates i) (dates j) hn]
    exact Fin.sum_univ_eq_sum_range (fun t : ℕ => (x t i-x t j)*(z t i-z t j)) n
  rw [← pool y, ← pool x]
  exact normalEquationPairSlope w (fun t : Fin n => x t) (fun t : Fin n => y t) mass b rank

/-- Synthetic DiD with a single untreated interactive factor. Signed
unit weights contrast treated and donor units; signed time weights
contrast post and pre periods. Each contrast sums to zero. -/
theorem syntheticFactorGap {U T : Type*} [Fintype U] [Fintype T]
    (unit alpha loading : U → ℝ) (time period factor : T → ℝ) (effect : U → T → ℝ)
    (hu : ∑ i, unit i = 0) (ht : ∑ t, time t = 0) :
    (∑ i, unit i * ∑ t, time t * (alpha i + period t + loading i*factor t + effect i t)) -
      (∑ i, unit i * ∑ t, time t * effect i t) =
      (∑ i, unit i*loading i) * ∑ t, time t*factor t := by
  have inner i :
      (∑ t, time t * (alpha i + period t + loading i*factor t + effect i t)) =
      (∑ t, time t*period t) + loading i*(∑ t, time t*factor t) + ∑ t, time t*effect i t := by
    simp_rw [mul_add]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ht, zero_mul, zero_add]
    simp_rw [mul_left_comm (time _) (loading i), Finset.mul_sum]
  simp_rw [inner, mul_add, ← mul_assoc]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hu, zero_mul, zero_add, add_sub_cancel_right]

/-- Two-period illustration under a common untreated trend, homogeneous
direct effect, and an additive spillover per exposed unit. -/
theorem pooledExposureGap (trend direct spill treatedShare controlShare : ℝ) :
    (trend+direct+treatedShare*spill)-(trend+controlShare*spill)-direct =
      (treatedShare-controlShare)*spill := by ring

/-- Within a baseline profile, the two joint probabilities are cohort
probability times conditional probability of the target exposure.
The outcome regressions predict the change in each cohort at that exposure. -/
theorem exposureScoreBias (a b q r m1 m0 f1 f0 : ℝ) (hq : q ≠ 0) (hr : r ≠ 0) :
    (a/q*(m1-f1) - b/r*(m0-f0) + (f1-f0)) - (m1-m0) =
      (a-q)/q*(m1-f1) - (b-r)/r*(m0-f0) := by
  field_simp
  ring

theorem exposureScoreCorrect (a b q r m1 m0 f1 f0 : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (treated : a = q ∨ m1 = f1) (control : b = r ∨ m0 = f0) :
    a/q*(m1-f1) - b/r*(m0-f0) + (f1-f0) = m1-m0 := by
  apply sub_eq_zero.mp
  rw [exposureScoreBias _ _ _ _ _ _ _ _ hq hr]
  rcases treated with h | h <;> rcases control with k | k <;> simp [h,k]

/-- didint weights each cell by size/total, then divides its centered
signal by cell size. Signal entries for absent IDs are set to zero.
The difference between joint and diagonal variance estimates thus uses
a common denominator and only cross products from overlapping IDs. -/
theorem sharedCellVarianceGap {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (signal : I → K → ℝ) (size : K → ℝ) (pos : ∀ k, 0 < size k) :
    let total := ∑ k, size k
    let h := fun i k => size k / total * signal i k / size k
    (∑ i, (∑ k, h i k)^2) - (∑ i, ∑ k, (h i k)^2) =
      (∑ i, ∑ k, ∑ l ∈ Finset.univ.erase k, signal i k * signal i l) / total^2 := by
  intro total h
  rw [Matching.subclassVarianceDifference h]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [h]
  by_cases hz : total = 0
  · simp [hz]
  field_simp [hz, (pos k).ne', (pos l).ne']
  <;> ring

/-- For a fixed cohort, date and baseline, the change in the raw DiD from
adding later adopters is their share of pooled controls times the difference
between the never-treated and later-adopter mean changes. -/
theorem comparisonPoolGap (treated never later nNever nLater : ℝ)
    (positive : 0 < nNever + nLater) :
    (treated - (nNever*never + nLater*later)/(nNever+nLater)) -
      (treated-never) = nLater/(nNever+nLater)*(never-later) := by
  field_simp [positive.ne']
  ring

/-- Event-time change when some cohorts exit follow-up. The later
mean uses the continuing counties; the earlier mean includes both groups.
The within-cohort term uses the same county weights at both horizons. -/
theorem eventTimeComposition {I : Type*} [Fintype I]
    (w before after : I → ℝ) (exitShare exitMean : ℝ) :
    (∑ i, w i * after i) -
      ((1-exitShare)*(∑ i, w i * before i) + exitShare*exitMean) =
      (∑ i, w i*(after i-before i)) +
        exitShare*((∑ i, w i*before i) - exitMean) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The effect of changing both SDiD weight vectors includes the product
of their changes, in addition to the two changes evaluated separately. -/
theorem syntheticWeightInteraction {U T : Type*} [Fintype U] [Fintype T]
    (u du : U → ℝ) (t dt : T → ℝ) (y : U → T → ℝ) :
    (∑ i, ∑ j, (u i + du i) * (t j + dt j) * y i j) =
      (∑ i, ∑ j, u i * t j * y i j) + (∑ i, ∑ j, du i * t j * y i j) +
      (∑ i, ∑ j, u i * dt j * y i j) + (∑ i, ∑ j, du i * dt j * y i j) := by
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

end CausalEconometrics.DifferenceInDifferences
namespace CausalEconometrics.DifferenceInDifferences
/-- Under common autoregressive persistence, the total response is the
sum of past structural treatment increments propagated to the horizon. -/
theorem dynamicEventResponse (rho : ℝ) (total delta : ℕ → ℝ)
    (impact : total 0 = delta 0)
    (step : ∀ k, total (k+1) = rho*total k + delta (k+1)) (k : ℕ) :
    total k = ∑ j ∈ Finset.range (k+1), rho^(k-j)*delta j := by
  induction k with
  | zero => simpa using impact
  | succ k ih =>
    rw [step, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [show k+1-j = (k-j)+1 by omega, pow_succ]
    ring
/-- Fix the adoption-year cohort weights. If missing later changes have
cohort-specific bounds, the aggregate change has this exact range. -/
theorem missingHorizonRange {G : Type*} [Fintype G] (w lo hi : G → ℝ)
    (observed target : ℝ) (mass : ∀ g, 0 ≤ w g) (bounds : ∀ g, lo g ≤ hi g) :
    (∃ change : G → ℝ, (∀ g, change g ∈ Set.Icc (lo g) (hi g)) ∧
      target = observed + ∑ g, w g * change g) ↔
      target ∈ Set.Icc (observed + ∑ g, w g * lo g) (observed + ∑ g, w g * hi g) := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨add_le_add_left (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hd g).1 (mass g)) _,
      add_le_add_left (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hd g).2 (mass g)) _⟩
  · intro h
    let L := observed + ∑ g, w g * lo g
    let H := observed + ∑ g, w g * hi g
    change L ≤ target ∧ target ≤ H at h
    obtain ⟨t,ht,eq⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, target = (1-t)*L+t*H := by
      rcases (h.1.trans h.2).eq_or_lt with e | lt
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [h.1,h.2]⟩
      · refine ⟨(target-L)/(H-L),⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr lt.le),
          (div_le_one (sub_pos.mpr lt)).2 (by linarith [h.2])⟩,?_⟩
        field_simp [(sub_pos.mpr lt).ne']; ring
    refine ⟨fun g => (1-t)*lo g+t*hi g,fun g => ?_,?_⟩
    · change lo g ≤ (1-t)*lo g+t*hi g ∧ (1-t)*lo g+t*hi g ≤ hi g
      constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (bounds g)),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (bounds g))]
    · rw [eq]
      simp_rw [mul_add,show ∀ g c x, w g*(c*x) = c*(w g*x) by intro g c x;ring,
        Finset.sum_add_distrib,← Finset.mul_sum]
      dsimp [L,H]; ring

end CausalEconometrics.DifferenceInDifferences
