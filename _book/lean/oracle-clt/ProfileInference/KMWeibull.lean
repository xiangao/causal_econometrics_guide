import ProfileInference.KMModel

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

def duration (l k η u : ℝ) := (1/l) * (-log u / exp η)^(1/k)
def surv (l k η t : ℝ) := exp (-(l*t)^k * exp η)

theorem survBounds (l k η t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    0 < surv l k η t ∧ surv l k η t ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (rpow_nonneg (mul_nonneg hl ht) _)) (exp_pos _).le)⟩

/-- The generator divides by λ, so λ is an inverse time scale. -/
theorem inverse {l k u t : ℝ} (η : ℝ) (hl : 0 < l) (hk : 0 < k)
    (hu : 0 < u) (h : u ≤ 1) (ht : 0 ≤ t) :
    t < duration l k η u ↔ u < surv l k η t := by
  have p : 0 ≤ -log u / exp η :=
    div_nonneg (neg_nonneg.mpr (log_nonpos hu.le h)) (exp_pos _).le
  rw [duration,one_div,lt_inv_mul_iff₀ hl,one_div,← rpow_lt_rpow_iff (mul_nonneg hl.le ht)
    (rpow_nonneg p _) hk,rpow_inv_rpow p hk.ne',lt_div_iff₀ (exp_pos η),
    surv,← log_lt_iff_lt_exp hu,neg_mul]
  constructor <;> intro j <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}

theorem generator {l k t : ℝ} (η : ℝ) (hl : 0 < l) (hk : 0 < k) (ht : 0 ≤ t)
    (unit : ∀ᵐ ω ∂P, 0 < U ω ∧ U ω ≤ 1)
    (uniform : ∀ x ∈ Set.Icc (0:ℝ) 1, P.real {ω | U ω < x} = x) :
    P.real {ω | t < duration l k η (U ω)} = surv l k η t := by
  have p := survBounds l k η t hl.le ht
  have h : {ω | t < duration l k η (U ω)} =ᵐ[P] {ω | U ω < surv l k η t} := by
    filter_upwards [unit] with ω e
    exact inverse η hl hk e.1 e.2 ht
  exact (congrArg ENNReal.toReal (measure_congr h)).trans (uniform _ ⟨p.1.le,p.2⟩)

theorem antitoneIndex {l t : ℝ} (k : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    Antitone (fun η => surv l k η t) := by
  intro x y h
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (exp_le_exp.mpr h)
    (neg_nonpos.mpr (rpow_nonneg (mul_nonneg hl ht) _)))

end
end CausalEconometrics.KM
