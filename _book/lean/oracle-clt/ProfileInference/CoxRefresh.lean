import ProfileInference.CoxCoverage

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}

def draw (U : ℕ → Ω → Z) (ω : Ω) (i : ℕ) := U i ω
def refresh (U : ℕ → Ω → Z) (i : ℕ) (v : Ω × Z) := Function.update (draw U v.1) i v.2

theorem refreshMap (data : Sample μ P U) (i : ℕ) :
    (μ.prod P).map (refresh U i) = μ.map (draw U) := by
  let S := {j : ℕ | j ≠ i}
  let v (ω : Ω) (j : S) := U j ω
  have mv : Measurable v := Measurable.of_eval fun j => data.meas j
  have dis : Disjoint S {i} := Set.disjoint_singleton_right.mpr (by simp [S])
  have ind : IndepFun v (U i) μ :=
    (data.ind.indepFun_set S {i} dis data.meas).comp measurable_id
      (measurable_pi_apply (⟨i,rfl⟩ : ({i} : Set ℕ)))
  have e := ind.map_prod_eq_prod_map_map mv.aemeasurable (data.meas i).aemeasurable
  rw [(data.law i).map_eq,← Measure.map_id (μ := P),Measure.map_prod_map μ P mv measurable_id] at e
  let join (p : (S → Z) × Z) (j : ℕ) := if h : j = i then p.2 else p.1 ⟨j,h⟩
  have mj : Measurable join := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · simpa [join,h] using (measurable_snd : Measurable (fun p : (S → Z) × Z => p.2))
    simp [join,h]; exact (measurable_pi_apply (⟨j,h⟩ : S)).comp
      (measurable_fst : Measurable (fun p : (S → Z) × Z => p.1))
  have l : join ∘ Prod.map v (id : Z → Z) = refresh U i := by
    funext p j
    by_cases h : j = i <;> simp [join,refresh,v,draw,h]
  have r : join ∘ (fun ω => (v ω,U i ω)) = draw U := by
    funext ω j
    by_cases h : j = i <;> simp [join,v,draw,h]
  rw [← l,← Measure.map_map mj (mv.prodMap measurable_id),← e,
    Measure.map_map mj (mv.prodMk (data.meas i)),r]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem refreshMeas (data : Sample μ P U) (i : ℕ) : Measurable (refresh U i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simp [refresh,h]; exact measurable_snd
  simp [refresh,h,draw]; exact (data.meas j).comp (measurable_fst : Measurable (@Prod.fst Ω Z))

theorem refreshLaw (data : Sample μ P U) (i : ℕ) :
    IdentDistrib (refresh U i) (draw U) (μ.prod P) μ :=
  ⟨(refreshMeas data i).aemeasurable,(Measurable.of_eval data.meas).aemeasurable,
    refreshMap data i⟩

theorem refreshTime [SFinite Λ] (data : Sample μ P U) (i : ℕ) :
    IdentDistrib (fun p : Ω × Z × ℝ => (refresh U i (p.1,p.2.1),p.2.2))
      (Prod.map (draw U) id) (μ.prod (P.prod Λ)) (μ.prod Λ) := by
  have md : Measurable (draw U) := Measurable.of_eval data.meas
  have mr := refreshMeas data i
  have s := measurePreserving_prodAssoc μ P Λ
  refine ⟨((mr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)).aemeasurable,(md.prodMap measurable_id).aemeasurable,?_⟩
  rw [← s.map_eq,Measure.map_map (by fun_prop) s.measurable]
  change ((μ.prod P).prod Λ).map (Prod.map (refresh U i) id) = _
  rw [← Measure.map_prod_map _ _ mr measurable_id,← Measure.map_prod_map _ _ md measurable_id,
    refreshMap data i]

end Design

end
end CausalEconometrics.Cox
