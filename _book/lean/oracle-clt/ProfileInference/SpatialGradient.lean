import ProfileInference.SpatialAggregate

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

/-- One arm at a given profile. The true joint probability and
outcome-change mean are a and m. The fitted values are q and f. -/
def correction (a m q f : ℝ) := f + a/q * (m-f)

theorem correctionDerivative (a m q f dq df : ℝ) (h : q ≠ 0) :
    HasDerivAt (fun r => correction a m (q+r*dq) (f+r*df))
      ((1-a/q)*df - a*(m-f)*dq/q^2) 0 := by
  have x := ((hasDerivAt_id' (0:ℝ)).mul_const dq).const_add q
  have y := ((hasDerivAt_id' (0:ℝ)).mul_const df).const_add f
  have e := y.fun_add (((hasDerivAt_const (0:ℝ) a).div x (by simpa using h)).fun_mul
    (y.const_sub m))
  simp only [Pi.div_apply,one_mul,zero_mul,add_zero] at e
  convert e using 1
  · rfl
  field_simp
  ring

theorem orthogonal (a m q f : ℝ) (ha : 0 < a) (hq : 0 < q) :
    (∀ dq df : ℝ, (1-a/q)*df - a*(m-f)*dq/q^2 = 0) ↔ q = a ∧ f = m := by
  constructor
  · intro h
    have e := h 0 1
    have d := h 1 0
    field_simp at e d
    simp [hq.ne',ha.ne',sub_eq_zero] at e d
    exact ⟨e,d.symm⟩
  rintro ⟨rfl,rfl⟩ dq df
  simp [hq.ne']

namespace Cell
variable {I : Type} [Fintype I] {D : Cell I} {p : I → ℝ}

theorem conditionalCorrection (o : D.Overlap p) (w : Bool) (q f : ℝ) :
    avg p (D.adjusted w (fun _ => q) (fun _ => f)) =
      correction (D.chance p w) (D.regression p w) q f := by
  rw [avg,armMoment,correction,chance,regression,← recover (o.positive w).ne' D.change]
  by_cases e : q = 0
  · simp [e,mul_div_cancel_left₀ _ o.mass.ne']
  field_simp [e,o.mass.ne']

theorem armDerivative (o : D.Overlap p) (w : Bool) (q f dq df : ℝ) (hq : 0 < q) :
    let a := D.chance p w
    let m := D.regression p w
    HasDerivAt (fun r => avg p (D.adjusted w (fun _ => q+r*dq) (fun _ => f+r*df)))
      ((1-a/q)*df - a*(m-f)*dq/q^2) 0 := by
  dsimp only
  simp_rw [conditionalCorrection o]
  exact correctionDerivative _ _ _ _ _ _ hq.ne'

end Cell

end
end CausalEconometrics.Spatial
