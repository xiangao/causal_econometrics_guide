import ProfileInference.BinaryIVRegression

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Bool} {V : Ω → ℝ}
  [IsProbabilityMeasure P]

def risk (P : Measure Ω) (Z : Ω → Bool) (V : Ω → ℝ) (a b : ℝ) :=
  ∫ ω, (V ω - (a + b * bit (Z ω))) ^ 2 ∂P

theorem armLoss (mz : Measurable Z) (pos : ∀ z, 0 < P.real {ω | Z ω = z})
    (hv : MemLp V 2 P) (z : Bool) (a b : ℝ) :
    (∫ ω in {w | Z w = z}, (V ω - (a + b * bit (Z ω))) ^ 2 ∂P) =
    (∫ ω in {w | Z w = z}, V ω ^ 2 ∂P) +
    P.real {w | Z w = z} * ((a + b * bit z - arm P Z z V)^2 - (arm P Z z V)^2) := by
  let c := a + b * bit z
  have e : Set.EqOn (fun ω => (V ω - (a + b * bit (Z ω))) ^ 2)
      (fun ω => V ω ^ 2 - (2*c) * V ω + c^2) {w | Z w = z} := by
    intro ω h
    change Z ω = z at h
    simp only [h,c]
    ring
  have i := hv.integrable_sq
  have j := (hv.integrable (by norm_num)).const_mul (2*c)
  rw [setIntegral_congr_fun (onArm mz z) e,
    integral_add (i.sub' j).integrableOn (integrable_const _),
    integral_sub i.integrableOn j.integrableOn,integral_const_mul,armIntegral z (pos z) V,
    setIntegral_const,smul_eq_mul]
  unfold c
  ring

theorem lossGap (mz : Measurable Z) (pos : ∀ z, 0 < P.real {ω | Z ω = z})
    (hv : MemLp V 2 P) (a b : ℝ) :
    risk P Z V a b - risk P Z V (arm P Z false V) (contrast P Z V) =
      P.real {w | Z w = true} * (a + b - arm P Z true V)^2 +
      P.real {w | Z w = false} * (a - arm P Z false V)^2 := by
  have split (x y : ℝ) := total mz
    (hv.sub ((memLp_const x).add ((bitL2 mz).const_mul y))).integrable_sq
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] at split
  unfold risk
  rw [split,split (arm P Z false V) (contrast P Z V)]
  simp only [armLoss mz pos hv]
  simp [contrast,bit]
  ring

theorem ols (mz : Measurable Z) (pos : ∀ z, 0 < P.real {ω | Z ω = z})
    (hv : MemLp V 2 P) (a b : ℝ) :
    (∀ x y, risk P Z V a b ≤ risk P Z V x y) ↔
      a = arm P Z false V ∧ b = contrast P Z V := by
  constructor
  · intro best
    have h := sub_nonpos.mpr (best (arm P Z false V) (contrast P Z V))
    rw [lossGap mz pos hv] at h
    have h₁ := mul_nonneg (pos true).le (sq_nonneg (a + b - arm P Z true V))
    have h₀ := mul_nonneg (pos false).le (sq_nonneg (a - arm P Z false V))
    have e₀ : a = arm P Z false V := by
      by_contra hn
      linarith [mul_pos (pos false) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    have e₁ : a + b = arm P Z true V := by
      by_contra hn
      linarith [mul_pos (pos true) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    exact ⟨e₀,by unfold contrast; linarith⟩
  · rintro ⟨rfl,rfl⟩ x y
    apply sub_nonneg.mp
    rw [lossGap mz pos hv]
    exact add_nonneg (mul_nonneg (pos true).le (sq_nonneg _))
      (mul_nonneg (pos false).le (sq_nonneg _))

theorem Trial.olsRatio (D : Trial Ω) (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (hy : ∀ d, MemLp (D.Y d) 2 P) (pos : 0 < P.real D.C) (a b u v : ℝ)
    (reduced : ∀ x y, risk P D.Z D.outcome a b ≤ risk P D.Z D.outcome x y)
    (stage : ∀ x y, risk P D.Z D.received u v ≤ risk P D.Z D.received x y) :
    0 < v ∧ b / v = D.late P := by
  have r : MemLp D.received 2 P := bitL2 (D.muptake h)
  rw [((ols h.mz h.overlap (D.outcomeL2 h hy) a b).mp reduced).2,
    ((ols h.mz h.overlap r u v).mp stage).2]
  exact D.wald h hm (fun d => (hy d).integrable (by norm_num)) pos

end
end CausalEconometrics.BinaryIV
