import CausalEconometricsLean.TerzaRank

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

theorem smooth (d : Bool) (x r s : ℝ) :
    |slope d x r - slope d x s| ≤ |r-s| := by
  have core (a b : ℝ) (lt : b < a) :
      0 ≤ slope d x a - slope d x b ∧ slope d x a - slope d x b ≤ a-b := by
    have e := (envelope d x a b).1
    have f := (envelope d x b a).1
    constructor
    · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr lt)
      nlinarith
    · have k := ordered d (add_lt_add_left lt x)
      rw [slope,slope]
      linarith
  rcases lt_trichotomy r s with h|h|h
  · rw [abs_sub_comm,abs_sub_comm r,abs_of_nonneg (core s r h).1,abs_of_pos (sub_pos.mpr h)]
    exact (core s r h).2
  · simp [h]
  · rw [abs_of_nonneg (core r s h).1,abs_of_pos (sub_pos.mpr h)]
    exact (core r s h).2

variable {I : Type} [Fintype I] (d : I → Bool) (x w : I → ℝ)
def test (r : ℝ) := ∑ i, w i * offset (d i) (x i) r
def rate (r : ℝ) := ∑ i, w i * slope (d i) (x i) r

theorem testSlope (r : ℝ) : HasDerivAt (test d x w) (rate d x w r) r := by
  apply HasDerivAt.sum
  exact fun i _ => (gradient (d i) (x i) r).const_mul _

theorem modulus (r s : ℝ) :
    |rate d x w r - rate d x w s| ≤ (∑ i, |w i|)*|r-s| := by
  rw [rate,rate,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (smooth _ _ _ _) (abs_nonneg _)

/-- A covering grid plus derivative margins gives a strictly increasing
contrast on the full search interval. -/
theorem margin {a b ε : ℝ} (grid : Finset ℝ)
    (cover : ∀ t ∈ Icc a b, ∃ u ∈ grid, |t-u| ≤ ε)
    (lb : ∀ u ∈ grid, ε*(∑ i, |w i|) < rate d x w u)
    (t : ℝ) (ht : t ∈ Icc a b) : 0 < rate d x w t := by
  obtain ⟨u,hu,h⟩ := cover t ht
  have z := (modulus d x w t u).trans
    (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  nlinarith [(abs_le.mp z).1,lb u hu]

theorem separation {a b : ℝ} (pos : ∀ t ∈ Icc a b, 0 < rate d x w t)
    {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (h : test d x w r = test d x w s) : r = s := by
  have strict : StrictMonoOn (test d x w) (Icc a b) := by
    intro p hp q hq lt
    have c := continuous_iff_continuousAt.mpr fun t => (testSlope d x w t).continuousAt
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn
      (fun t _ => testSlope d x w t)
    have v := pos t ⟨hp.1.trans ht.1.le,ht.2.le.trans hq.2⟩
    rw [e] at v
    exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr lt)).mp v)
  exact strict.injOn hr hs h

theorem separates {a b : ℝ} (U : Submodule ℝ (I → ℝ))
    (ann : ∀ z ∈ U, ∑ i, w i * z i = 0)
    (pos : ∀ t ∈ Icc a b, 0 < rate d x w t)
    {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (fit : adjust d x r - adjust d x s ∈ U) : r = s := by
  apply separation d x w pos hr hs
  have e := ann _ fit
  simp only [Pi.sub_apply,adjust,mul_sub,Finset.sum_sub_distrib] at e
  exact sub_eq_zero.mp e

end
end CausalEconometrics.Terza
