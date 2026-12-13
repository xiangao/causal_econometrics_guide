import ProfileInference.CoxRatio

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

def tiltMark (D : Design Z J) (b : J → ℝ) (f : (J → ℝ) → ℝ) (a : Z) :=
  D.mass b a * f (D.x a)

def envelope (D : Design Z J) (b : J → ℝ) (f : (J → ℝ) → ℝ) (a : Z) :=
  exp (lin (D.x a) b + size (D.x a)) * size (D.x a) * |f (D.x a)|

structure Mark (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) : Prop where
  meas : Measurable f
  raw : Integrable (f ∘ D.x) P
  weighted : Integrable (D.tiltMark b f) P
  localInt : Integrable (D.envelope b f) P

theorem expDiff {x y z : ℝ} (a : x ≤ z) (c : y ≤ z) :
    |exp x - exp y| ≤ exp z * |x-y| := by
  have bound (u v : ℝ) (h : u ≤ z) : exp u-exp v ≤ exp z * |u-v| := by
    have k := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
    rw [← exp_add,add_sub_cancel] at k
    calc
      _ ≤ exp u * (u-v) := by linarith
      _ ≤ exp u * |u-v| := by gcongr;exact le_abs_self _
      _ ≤ _ := by gcongr
  exact abs_sub_le_iff.mpr ⟨bound x y a,by rw [abs_sub_comm];exact bound y x c⟩

omit [MeasurableSpace Z] in
theorem tiltBound (D : Design Z J) (b c : J → ℝ) (f : (J → ℝ) → ℝ)
    (a : Z) (q : dist c b ≤ 1) :
    |D.tiltMark c f a-D.tiltMark b f a| ≤ D.envelope b f a * dist c b := by
  have p : 0 ≤ size (D.x a) := by unfold size; positivity
  have l := lip (D.x a) b c
  have m := mul_le_of_le_one_right p q
  have h := expDiff (x := lin (D.x a) c) (y := lin (D.x a) b)
    (z := lin (D.x a) b+size (D.x a)) (by linarith [le_abs_self (lin (D.x a) c-lin (D.x a) b)])
    (by linarith)
  unfold tiltMark mass envelope
  rw [← sub_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left l
    (exp_pos _).le)) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

namespace Regular
variable (h : D.Regular P τ)
include h

theorem moving (data : Sample μ P U) (m : D.Mark P b f) :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → J → ℝ, Tendsto c atTop (𝓝 b) →
      Near (fun n => D.emp (fun j => U j ω) (D.tiltMark (c n) f) n)
        (fun j => D.survSum P (D.tiltMark b f) (D.y (U j ω))) := by
  have mf : Measurable (f ∘ D.x) := m.meas.comp (Measurable.of_eval h.mx)
  have l := h.rows data ((h.massMeas b).mul mf) m.weighted
  have ma : Measurable (fun a => |f (D.x a)|) := by simpa [Function.comp] using mf.norm
  have g := BLP.Model.strong data
    ((((h.linMeas b).add h.sizeMeas).exp.mul h.sizeMeas).mul ma) m.localInt
  filter_upwards [l,g] with ω k s
  intro c u ε e
  have r := s.mul (u.dist tendsto_const_nhds (b := b))
  rw [dist_self,mul_zero] at r
  filter_upwards [k _ (half_pos e),r.eventually (gt_mem_nhds (half_pos e)),
    Metric.tendsto_nhds.mp u 1 one_pos] with n y v t
  intro i hi
  apply (abs_sub_le _ (D.emp (fun j => U j ω) (D.tiltMark b f) n i) _).trans
  rw [← add_halves ε]
  refine add_le_add ((KM.meanBound _ _ _).trans (le_trans ?_ v.le)) (y i hi)
  unfold KM.deviation scoreMean
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro j _
  simp only [Pi.mul_apply,tiltMark]
  split
  · exact D.tiltBound b (c n) f _ t.le
  simp only [sub_self,abs_zero]
  unfold size
  positivity

end Regular
end Design

end
end CausalEconometrics.Cox
