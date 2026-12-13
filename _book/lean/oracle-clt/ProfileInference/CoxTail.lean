import ProfileInference.CoxRows

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

def emp (D : Design Z J) (z : ℕ → Z) (f : Z → ℝ) (n i : ℕ) :=
  scoreMean n (fun j => if D.y (z i) ≤ D.y (z j) then f (z j) else 0)

def survSum (D : Design Z J) (P : Measure Z) (f : Z → ℝ) (t : ℝ) :=
  ∫ a, if t ≤ D.y a then f a else 0 ∂P

namespace Regular
variable (h : D.Regular P τ) {f g : Z → ℝ}
include h

theorem tailInt (i : Integrable f P) (t : ℝ) :
    Integrable (fun a => if t ≤ D.y a then f a else 0) P :=
  i.indicator (measurableSet_le measurable_const h.my)

theorem tailPos (i : Integrable f P) (p : ∀ a, 0 ≤ f a) : Antitone (D.survSum P f) := by
  intro t s q
  apply integral_mono (h.tailInt i s) (h.tailInt i t)
  intro a
  dsimp
  split_ifs <;> first | exact le_rfl | exact p _ | linarith

theorem tailSub (i : Integrable f P) (j : Integrable g P) :
    D.survSum P (fun a => f a-g a) = fun t => D.survSum P f t-D.survSum P g t := by
  ext t
  unfold survSum
  rw [← integral_sub (h.tailInt i t) (h.tailInt j t)]
  apply integral_congr_ae
  filter_upwards with a
  split <;> simp

theorem tailMeas (i : Integrable f P) : Measurable (D.survSum P f) := by
  have g := h.tailPos i.abs (fun _ => abs_nonneg _)
  have k := h.tailPos (i.abs.sub i) (fun a => sub_nonneg.mpr (le_abs_self (f a)))
  have e : f = fun a => |f a| - (|f a| - f a) := funext fun a => by ring
  rw [e]
  change Measurable (D.survSum P (fun a => |f a| - ((fun a => |f a|) - f) a))
  rw [h.tailSub i.abs (i.abs.sub i)]
  exact g.measurable.sub k.measurable

theorem positiveRows (data : Sample μ P U) (m : Measurable f) (i : Integrable f P)
    (p : ∀ a, 0 ≤ f a) :
    ∀ᵐ ω ∂μ, Near (D.emp (fun j => U j ω) f)
      (fun j => D.survSum P f (D.y (U j ω))) := by
  have l := BLP.Model.strong data m i
  have k := KM.uniformLaw data h.my m i p τ
  filter_upwards [l,k] with ω a b
  let z j := U j ω
  have e : D.emp z f = fun n j => scoreMean n (f ∘ z) -
      KM.empirical n (D.y ∘ z) (f ∘ z) (D.y (z j)) false := by
    funext n j
    unfold emp KM.empirical scoreMean
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro l _
    simp only [KM.count,Bool.false_eq_true,↓reduceIte,Function.comp_apply]
    split_ifs <;> first | simp; done | linarith
  have d (t) : D.survSum P f t = (∫ a, f a ∂P) - KM.law P D.y f t false := by
    rw [survSum,KM.law,← integral_sub i (KM.markInt h.my i t false)]
    apply integral_congr_ae
    filter_upwards with u
    simp only [KM.count,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> first | simp; done | linarith
  rw [e]
  intro ε pos
  filter_upwards [Metric.tendsto_nhds.mp a _ (half_pos pos),b _ (half_pos pos)] with n l r
  intro j _
  have q := r _ (h.time (z j)) false
  rw [Real.dist_eq] at l
  rw [d,abs_le]
  constructor <;> linarith! only [abs_le.mp q,abs_le.mp l.le]

theorem rows (data : Sample μ P U) (m : Measurable f) (i : Integrable f P) :
    ∀ᵐ ω ∂μ, Near (D.emp (fun j => U j ω) f)
      (fun j => D.survSum P f (D.y (U j ω))) := by
  have ma : Measurable (fun a => |f a|) := by simpa only [Real.norm_eq_abs] using m.norm
  have l := h.positiveRows data ma i.abs (fun _ => abs_nonneg _)
  have k := h.positiveRows data (ma.sub m) (i.abs.sub i)
    (fun a => sub_nonneg.mpr (le_abs_self (f a)))
  filter_upwards [l,k] with ω a b
  have q := a.sub b
  have e : (fun a => |f a| - (|f a| - f a)) = f := funext fun a => by ring
  have w := h.tailSub i.abs (i.abs.sub i)
  simp only [Pi.sub_apply,e] at w
  rw [w]
  convert q using 1
  funext n j
  unfold emp scoreMean
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [Pi.sub_apply]
  split <;> ring

end Regular
end Design

end
end CausalEconometrics.Cox
