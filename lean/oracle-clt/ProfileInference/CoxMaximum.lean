import ProfileInference.CoxHistory

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Timeline
variable {J : Type} {n i j k : ℕ} {z : Path J} {t : ℝ}
variable [Fintype J] {b d : J → ℝ}

open Influence

def radius (n : ℕ) (d : J → ℝ) (x : ℕ → J → ℝ) :=
  2 * Real.sqrt (Real.sqrt (∑ j ∈ range n, |lin (x j) d| ^ 4)) / Real.sqrt n

theorem radiusMeas (n : ℕ) (d : J → ℝ) : Measurable (radius n d) := by
  have m (j : ℕ) : Measurable (fun x : ℕ → J → ℝ => |lin (x j) d|) := by
    simpa only [Real.norm_eq_abs,Function.comp_def] using
      ((Design.measurableLin d).comp (measurable_pi_apply j)).norm
  exact (((Finset.measurable_sum (range n) fun j _ => (m j).pow_const 4).sqrt.sqrt).const_mul
    2).div_const _

theorem slotBound (n : ℕ) (b d : J → ℝ) (z : Path J) (p : k < n) :
    |slot n b d z k| ≤ radius n d (fun j => (z j).1) := by
  obtain ⟨o,e⟩ := arrange n z
  rw [selected b d ((o.keep k).mp p) (e k p)]
  apply termBound _ _ _ ((o.keep k).mp p) (Real.sqrt_nonneg _)
  intro i hi
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact single_le_sum (f := fun j => |lin (z j).1 d| ^ 4)
    (fun _ _ => by positivity) (mem_range.mpr hi)

theorem vanishing {x : ℕ → J → ℝ} {L : ℝ}
    (g : Tendsto (fun n => scoreMean n (fun j => |lin (x j) d|^4)) atTop (𝓝 L)) :
    Tendsto (fun n => radius n d x) atTop (𝓝 0) := by
  have l := ((g.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt.sqrt).const_mul 2
  simp only [Real.sqrt_zero,mul_zero] at l
  apply l.congr
  intro n
  unfold scoreMean radius
  rw [div_div,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
    Real.mul_self_sqrt (Nat.cast_nonneg _),Real.sqrt_div (by positivity),mul_div_assoc]

end Timeline
open Influence ATT
open Timeline
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {n i k : ℕ} {f : Past J → ℝ}
namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem small (d : J → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => radius n d (fun i => D.x (U i ω))) atTop (𝓝 0) := by
  have a : Measurable (fun z => |lin (D.x z) d|) := by
    simpa only [Real.norm_eq_abs] using (h.linMeas d).norm
  filter_upwards [BLP.Model.strong data (a.pow_const 4) (h.power d 4)] with ω l
  exact vanishing l

end Regular
end Design

end
end CausalEconometrics.Cox
