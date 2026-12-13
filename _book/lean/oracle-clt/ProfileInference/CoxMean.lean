import ProfileInference.CoxMoving

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}

def avg (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) (t : ℝ) :=
  D.survSum P (D.tiltMark b f) t / D.risk P b t

def cap (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) (τ : ℝ) :=
  (∫ a, |D.tiltMark b f a| ∂P) / D.risk P b τ

def sampleAvg (D : Design Z J) (z : ℕ → Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) (n i : ℕ) :=
  center n (D.weight z (fun _ => 0) i b) (fun j => f (D.x (z j)))

omit [MeasurableSpace Z] in
theorem ratio (D : Design Z J) (z : ℕ → Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) (n i : ℕ) :
    D.sampleAvg z b f n i = D.emp z (D.tiltMark b f) n i /
      D.emp z (D.tiltMark b (fun _ => 1)) n i := by
  by_cases hn : n = 0
  · simp [sampleAvg,center,total,emp,scoreMean,hn]
  unfold emp scoreMean
  rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  simp [sampleAvg,center,moment,total,weight,base,tiltMark,mass,ite_mul]

namespace Regular
variable (h : D.Regular P τ) (m : D.Mark P b f)
include h m

theorem avgMeas : Measurable (D.avg P b f) :=
  (h.tailMeas m.weighted).div (h.anti b).measurable

theorem avgBound {t : ℝ} (l : t ≤ τ) : |D.avg P b f t| ≤ D.cap P b f τ := by
  have p := h.lastPos b
  have u := h.anti b l
  rw [avg,abs_div,abs_of_pos (p.trans_le u),cap]
  refine div_le_div₀ (integral_nonneg fun a => abs_nonneg _) ?_ p u
  unfold survSum
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono (h.tailInt m.weighted t).abs m.weighted.abs
  intro a
  dsimp
  split <;> simp

theorem means (one : D.Mark P b (fun _ => 1)) (data : Sample μ P U) :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → J → ℝ, Tendsto c atTop (𝓝 b) →
      Near (fun n => D.sampleAvg (fun j => U j ω) (c n) f n)
        (fun j => D.avg P b f (D.y (U j ω))) := by
  filter_upwards [h.moving data m,h.moving data one] with ω a d
  intro c l
  have eq : D.survSum P (D.tiltMark b (fun _ => 1)) = D.risk P b := by
    funext t
    simp [risk,active,survSum,tiltMark]
  have v := d c l
  simp only [eq] at v
  have q := (a c l).div v (fun j => h.avgBound m (h.time (U j ω)).2)
    (h.lastPos b) (fun j => h.anti b (h.time (U j ω)).2)
  simpa only [avg,← ratio] using q

end Regular
end Design

end
end CausalEconometrics.Cox
