import ProfileInference.CoxPayments

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
open Timeline
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {n i k : ℕ} {f : Past J → ℝ}

def trace (D : Design Z J) (U : ℕ → Ω → Z) (ω : Ω) := D.panel (draw U ω)

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

theorem distinctTime {j : ℕ} (a : j ≠ i) :
    ∀ᵐ ω ∂μ, D.event (U i ω) = true → D.y (U i ω) ≠ D.y (U j ω) := by
  let g (ω) := (U j ω,U i ω)
  have mg : Measurable g := (data.meas j).prodMk (data.meas i)
  have e : μ.map g = P.prod P := by
    rw [show μ.map g = _ from (data.ind.indepFun a).map_prod_eq_prod_map_map
      (data.meas j).aemeasurable (data.meas i).aemeasurable,(data.law i).map_eq,(data.law j).map_eq]
  let v (p : Z × Z) := D.event p.2 = true → D.y p.2 ≠ D.y p.1
  have l : MeasurableSet {p | v p} := (measurable_snd h.eventSet).imp
    (measurableSet_eq_fun (h.my.comp measurable_snd) (h.my.comp measurable_fst)).compl
  apply ae_of_ae_map mg.aemeasurable (p := v)
  rw [e]
  exact (Measure.ae_prod_iff_ae_ae l).mpr (Eventually.of_forall fun a => h.diffuse (D.y a))

theorem failureRank (n i : ℕ) :
    ∀ᵐ ω ∂μ, D.event (U i ω) = true →
      Timeline.pos n (D.trace U ω) i = count n (D.trace U ω) (D.y (U i ω)) := by
  have v (j : ℕ) : ∀ᵐ ω ∂μ, D.event (U i ω) = true → j < i → D.y (U i ω) ≠ D.y (U j ω) := by
    by_cases l : j < i
    · filter_upwards [h.distinctTime data l.ne] with ω q using fun p _ => q p
    exact Eventually.of_forall fun _ _ u => (l u).elim
  filter_upwards [ae_all_iff.mpr v] with ω a
  intro p
  unfold Timeline.pos Timeline.count
  congr 1
  apply filter_congr
  intro j _
  exact ⟨fun e => e.resolve_right (fun c => a j p c.2 c.1.symm),Or.inl⟩

theorem slotEq (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) :
    ∀ᵐ ω ∂μ, f (past n b d k (D.trace U ω))*slot n b d (D.trace U ω) k =
      ∑ i ∈ range n, D.paid n b d k f i (draw U ω) := by
  filter_upwards [ae_all_iff.mpr (h.failureRank data n)] with ω a
  rw [slot,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases p : D.event (U i ω) = true
  · rw [a i p]
    simp only [Timeline.term,paid,payment,test,trace,panel,draw,p,↓reduceIte]
    by_cases r : count n (D.panel (draw U ω)) (D.y (U i ω)) = k
    · erw [ite_eq_left r,ite_eq_left r]
    erw [ite_eq_right r,ite_eq_right r,mul_zero,zero_mul]
  simp [Timeline.term,paid,trace,panel,draw,p]

theorem slotInt (n : ℕ) (b d : J → ℝ) (k : ℕ) :
    Integrable (fun ω => slot n b d (D.trace U ω) k) μ := by
  have a (i) (hi : i ∈ range n) := h.paidInt data (f := fun _ => 1)
    measurable_const zero_le_one (fun _ => (abs_one (α := ℝ)).le) b d k (mem_range.mp hi)
  apply (integrable_finsetSum _ a).congr
  filter_upwards [h.slotEq data n b d k (fun _ => 1)] with ω w
  simpa only [one_mul,Function.comp_apply] using w.symm

theorem slotZero (law : D.Hazard P τ b Λ) (n : ℕ) (d : J → ℝ) (k : ℕ)
    {M : ℝ} (mf : Measurable f) (m : 0 ≤ M) (l : ∀ x, |f x| ≤ M) :
    (∫ ω, f (past n b d k (D.trace U ω))*slot n b d (D.trace U ω) k ∂μ) = 0 :=
  (integral_congr_ae (h.slotEq data n b d k f)).trans (h.paidZero data mf m l law d n k)

end Regular
end Design

end
end CausalEconometrics.Cox
