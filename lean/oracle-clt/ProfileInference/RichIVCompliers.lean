import ProfileInference.RichIVScore

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

structure Model {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (D : Trial Ω) (P : Measure Ω) (p : Ω → ℝ) : Prop where
  assignment : Assignment P m D.Z p
  uptake : ∀ z, Measurable[m] (D.W z)
  outcomes : ∀ d, Measurable[m] (D.Y d)
  finite : ∀ d, MemLp (D.Y d) 2 P
  mono : D.MonotoneUptake P
  pos : 0 < P.real D.C

namespace Model
variable {D : Trial Ω} (h : Model m D P p)
include h

omit [IsProbabilityMeasure P] in
theorem complierSet : MeasurableSet D.C := by
  have e (z) := (h.uptake z).mono h.assignment.sub le_rfl
  exact (onArm (e false) false).inter (onArm (e true) true)

omit [IsProbabilityMeasure P] in
theorem outcome :
    Response P m D.Z D.C D.outcome D.gain (D.response (fun _ y => y)) := by
  refine ⟨fun z => @Trial.measurableSelect Ω m (D.W z) D.Y (h.uptake z) h.outcomes,?_,rfl,?_⟩
  · intro z
    change MemLp (fun ω => D.Y (D.W z ω) ω) 2 P
    rw [Trial.selectEq]
    have e := (h.uptake z).mono h.assignment.sub le_rfl
    exact MemLp.piecewise (onArm e true).nullMeasurableSet
      ((h.finite true).restrict _) ((h.finite false).restrict _)
  · filter_upwards [h.mono] with ω hm
    rw [D.switch,Set.indicator_of_notMem (show ω ∉ D.F from
      fun f => Bool.noConfusion ((hm f.1).symm.trans f.2)),sub_zero]
    rfl

theorem treatment :
    Response P m D.Z D.C D.received (fun _ => 1) (fun z => bit ∘ D.W z) := by
  refine ⟨fun z => (measurable_of_finite bit).comp (h.uptake z),
    fun z => bitL2 ((h.uptake z).mono h.assignment.sub le_rfl),rfl,?_⟩
  filter_upwards [h.mono] with ω hm
  cases e : D.W false ω <;> cases f : D.W true ω <;>
    simp [Trial.C,Set.indicator,e,f,bit] at hm ⊢

theorem stage :
    0 < moment P (residual D.Z p) D.received ∧
    moment P (residual D.Z p) D.received = ∫ ω in D.C, propensityVar p ω ∂P := by
  rw [h.assignment.richMoment h.complierSet h.treatment]
  simp only [mul_one]
  exact ⟨h.assignment.relevant h.pos,trivial⟩

theorem pliv :
    ratio P (residual D.Z p) D.received D.outcome =
    (∫ ω in D.C, propensityVar p ω * D.gain ω ∂P) /
      ∫ ω in D.C, propensityVar p ω ∂P := by
  rw [ratio,h.stage.2,h.assignment.richMoment h.complierSet h.outcome]

theorem ipsw (ip : MemLp (fun ω => 1 / p ω) 2 P)
    (ic : MemLp (fun ω => 1 / (1-p ω)) 2 P) :
    moment P (inverse D.Z p) D.received = P.real D.C ∧
    ratio P (inverse D.Z p) D.received D.outcome = D.late P := by
  rw [ratio,h.assignment.inverseMoment h.complierSet h.treatment ip ic,
    h.assignment.inverseMoment h.complierSet h.outcome ip ic]
  simp [Trial.late]

/-- Conditional LATE is a conditional expectation under the complier
measure. We only need versions on the support of that measure. -/
theorem conditionalWeight (hx : x ≤ m₀) (px : Measurable[x] p) :
    ratio P (residual D.Z p) D.received D.outcome =
    (∫ ω in D.C, propensityVar p ω * (P.restrict D.C)[D.gain | x] ω ∂P) /
      ∫ ω in D.C, propensityVar p ω ∂P := by
  have mv : Measurable[x] (propensityVar p) := px.mul (measurable_const.sub px)
  have g : MemLp D.gain 2 P := (h.finite true).sub (h.finite false)
  have v : MemLp (propensityVar p) 2 P := by
    apply MemLp.of_bound (mv.mono hx le_rfl).aestronglyMeasurable 1
    filter_upwards [h.assignment.overlap] with ω a
    rw [Real.norm_eq_abs,propensityVar,abs_of_pos (mul_pos a.1 (sub_pos.mpr a.2))]
    nlinarith [a.1,a.2]
  have t := condExp_mul_of_stronglyMeasurable_left mv.stronglyMeasurable
    ((v.integrable_mul g).integrableOn (s := D.C)) ((g.integrable (by norm_num)).integrableOn)
  rw [h.pliv]
  congr 1
  exact (integral_condExp hx (f := propensityVar p * D.gain) (μ := P.restrict D.C)).symm.trans
    (integral_congr_ae t)

end Model

end
end CausalEconometrics.RichIV
