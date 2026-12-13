import ProfileInference.HoldoutTraining

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]
variable (A B : T → Rule X) (E : T → Evaluation μ x)

structure Joint : Prop where
  member : Measurable (fun u : T × Z => (A u.1).take (x u.2))
  score : Measurable (fun u : T × Z => (E u.1).score u.2)

variable {A B E}

omit [IsProbabilityMeasure μ] in
theorem Joint.num (h : Joint A E) :
    Measurable (fun u : T × Z => (A u.1).numerator (E u.1) u.2) :=
  h.member.mul h.score

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem Joint.est (h : Joint A E) (s : Sample P μ U) (n : ℕ) :
    Measurable fun u : T × Ω => (A u.1).reported (E u.1) U n u.2 := by
  have m (i) : Measurable fun u : T × Ω => (u.1,U i u.2) :=
    measurable_fst.prodMk ((s.meas i).comp measurable_snd)
  simp_rw [realizedCount]
  exact (Finset.measurable_fun_sum _ (fun i _ => h.num.comp (m i))).div
    (Finset.measurable_fun_sum _ (fun i _ => h.member.comp (m i)))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem Joint.row (h : Joint A E) (s : Sample P μ U) (n i : ℕ) :
    Measurable fun u : T × Ω => (A u.1).rows (E u.1) U n i u.2 := by
  have m (j) : Measurable fun u : T × Ω => (u.1,U j u.2) :=
    measurable_fst.prodMk ((s.meas j).comp measurable_snd)
  exact ((h.num.comp (m i)).sub ((h.member.comp (m i)).mul (h.est s n))).div
    ((Finset.measurable_fun_sum _ (fun j _ => h.member.comp (m j))).div_const _)

theorem Joint.parameter (h : Joint A E) :
    Measurable fun t => (A t).target (E t) := by
  have eq (t) : (A t).target (E t) =
      (∫ z, (A t).numerator (E t) z ∂μ)/(A t).mass μ x := by
    exact congrArg (fun a => a / (A t).mass μ x) ((E t).valid (A t).column).symm
  simp_rw [eq]
  exact h.num.stronglyMeasurable.integral_prod_right'.measurable.div
    h.member.stronglyMeasurable.integral_prod_right'.measurable

def gapSE (A B : T → Rule X) (E : T → Evaluation μ x) (U : ℕ → Ω → Z) (t : T)
    (n : ℕ) (ω : Ω) := scoreSE n (fun i => gapRows (A t) (B t) (E t) U n i ω)

theorem trainedRanking (s : Sample P μ U) (a : Joint A E) (b : Joint B E)
    (pos : ∀ᵐ t ∂Q, 0 < (A t).mass μ x ∧ 0 < (B t).mass μ x ∧
      0 < Var[fun v => (A t).row (E t) v - (B t).row (E t) v; μ]) (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n => (Q.prod P) (event (fun t => gap (A t) (B t) (E t) U)
      (gapSE A B E U) (fun t => (A t).target (E t) - (B t).target (E t)) z n))
      atTop (𝓝 (level z)) := by
  apply averageWald
  · intro n
    apply measurableEvent _ _ ((a.est s n).sub (b.est s n)) _ (a.parameter.sub b.parameter)
    have m (i) : Measurable fun u : T × Ω =>
        gapRows (A u.1) (B u.1) (E u.1) U n i u.2 :=
      (a.row s n i).sub (b.row s n i)
    unfold gapSE scoreSE scoreSpread scoreMean
    fun_prop
  filter_upwards [pos] with t ht
  have h := (rankingInterval (A t) (B t) (E t) s ht.1 ht.2.1).2
  exact ⟨_,h.2.2 ht.2.2 z hz⟩

end
end CausalEconometrics.Holdout
