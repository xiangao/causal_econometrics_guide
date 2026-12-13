import ProfileInference.KMArea

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set

/-- Positive event-free status at t is known when follow-up goes
past t, or ends in withdrawal at t. Events win exact ties. -/
def known (t : ℝ) (r : ℝ × Bool) :=
  t < r.1 ∨ (t = r.1 ∧ r.2 = false)

def record (x y : ℝ) := (min x y,decide (x ≤ y))

theorem observable (t x y : ℝ) :
    known t (record x y) ↔ t < x ∧ t ≤ y := by
  by_cases h : x ≤ y
  · simp [record,known,h]
    exact fun ht => ht.le.trans h
  have k := lt_of_not_ge h
  simp [record,known,h,min_eq_right k.le]
  constructor
  · intro e
    rcases e with e|e <;> constructor <;> linarith
  intro e
  exact e.2.lt_or_eq

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {T C : Measure ℝ}
  {X Y W : Z → ℝ}

theorem endpoint [IsProbabilityMeasure C] (h : Model P T C X Y W) {t : ℝ} (p : 0 < pre C t) :
    (∫ z, if t < exitTime X Y z ∨ (t = exitTime X Y z ∧ status X Y z = false)
      then W z else 0 ∂P) / pre C t = target T t := by
  let f := ((Ioi t) ×ˢ (Ici t)).indicator (fun _ => (1:ℝ))
  have m : Measurable f := measurable_const.indicator (measurableSet_Ioi.prod measurableSet_Ici)
  have e (z) : (if t < exitTime X Y z ∨ (t = exitTime X Y z ∧ status X Y z = false)
      then W z else 0) = W z * f (X z,Y z) := by
    have k : (t < exitTime X Y z ∨ (t = exitTime X Y z ∧ status X Y z = false)) ↔
        (X z,Y z) ∈ (Ioi t) ×ˢ (Ici t) := observable t (X z) (Y z)
    unfold f
    split
    · rename_i ht; rw [Set.indicator_of_mem (k.mp ht),mul_one]
    rename_i ht; rw [Set.indicator_of_notMem (mt k.mpr ht),mul_zero]
  simp_rw [e]
  rw [h.average f m]
  unfold f
  rw [integral_indicator_const (μ := T.prod C) (1:ℝ) (measurableSet_Ioi.prod measurableSet_Ici)]
  simp only [smul_eq_mul,mul_one,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  exact mul_div_cancel_right₀ _ p.ne'

/-- Two deterministic event times, hence independent of any common
censoring law supported through τ. Every record is identical. -/
theorem beyond {τ t : ℝ} (h : τ < t) :
    ∃ x y, (∀ c ≤ τ, record x c = record y c) ∧ ¬ t < x ∧ t < y := by
  refine ⟨t,t+1,?_,lt_irrefl _,by linarith⟩
  intro c hc
  have a : c < t := hc.trans_lt h
  have b : c < t+1 := by linarith
  simp [record,a.not_ge,b.not_ge,min_eq_right a.le,min_eq_right b.le]

end
end CausalEconometrics.KM
