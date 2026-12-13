import ProfileInference.StaggeredLeadSpan

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
open Classical Projection
variable {I T G J : Type} [Fintype I] (D : Schedule I T G J)
  {g : G} {s t : T}

/-- In the lead's own cohort every post cell must provide a nonzero
constant. The magnitude depends only on the two sample sizes. -/
theorem ownCell (hs : D.Lead g s) (a : D.active g t) :
    D.required (D.weightAt g s) g t = (D.count (some g))⁻¹ + (D.count none)⁻¹ := by
  have ne : t ≠ s := by rintro rfl; exact hs.1 a
  have nb : t ≠ D.base g := by rintro rfl; exact D.prior _ a
  simp [required,offset,weightAt,ne,nb,hs.2.symm,signedShare,share]
  ring

variable [Fintype J]

theorem constantNeeded (h : D.Covered) (hs : D.Lead g s) (a : D.active g t)
    (hw : D.Spans (D.weightAt g s)) :
    ∃ v : J → ℝ, ∀ i, D.group i = some g → ∑ j, D.x i t j * v j = 1 := by
  obtain ⟨b,hb⟩ := hw
  let c := D.required (D.weightAt g s) g t
  have pc : 0 < c := by
    rw [show c = _ from D.ownCell hs a]
    exact add_pos (inv_pos.mpr (h _)) (inv_pos.mpr (h _))
  refine ⟨fun j => b g t j / c, fun i hi => ?_⟩
  simp only [← mul_div_assoc, ← sum_div, hb g t a i hi]
  exact div_self pc.ne'

omit [Fintype I] in
theorem hasIndicator (one : ∀ g t, D.active g t →
    ∃ j, ∀ i, D.group i = some g → D.x i t j = 1) : D.Constants := by
  intro g t a
  obtain ⟨j,hj⟩ := one g t a
  exact ⟨Pi.single j 1,fun i hi => by simp [Pi.single_apply, hj i hi]⟩

theorem scalarIff (E : Schedule I T G Unit) (h : E.Covered) :
    E.Constants ↔ ∀ g t, E.active g t → ∃ d : ℝ, d ≠ 0 ∧
      ∀ i, E.group i = some g → E.x i t () = d := by
  constructor
  · intro H k u a
    obtain ⟨v,hv⟩ := H k u a
    obtain ⟨o,ho⟩ := E.inhabitedGroup h (some k)
    have eq (i) (hi : E.group i = some k) : E.x i u () * v () = 1 := by simpa using hv i hi
    have nz : v () ≠ 0 := by
      intro z
      simpa [z] using eq o ho
    exact ⟨(v ())⁻¹,inv_ne_zero nz,fun i hi => eq_inv_of_mul_eq_one_left (eq i hi)⟩
  · intro H k u a
    obtain ⟨d,nz,hd⟩ := H k u a
    exact ⟨fun _ => d⁻¹, fun i hi => by simp [hd i hi, nz]⟩

variable [Fintype T]

def SameLeads : Prop :=
  ∀ g s, D.Lead g s → ∀ y, D.estimate true g s y = D.estimate false g s y

theorem sufficient (h : D.Covered) (c : D.Constants) : D.SameLeads :=
  fun _ _ hs => (D.leadIff h hs).mpr (D.allSpanned c _)

theorem criterion (h : D.Covered) (pre : ∀ k, ∃ u, D.Lead k u) :
    D.SameLeads ↔ D.Constants := by
  refine ⟨fun e k u a => ?_, D.sufficient h⟩
  obtain ⟨s,hs⟩ := pre k
  exact D.constantNeeded h hs a ((D.leadIff h hs).mp (e k s hs))

theorem binary (E : Schedule I T G Unit) (h : E.Covered)
    (one : ∀ k u, E.active k u → ∀ i, E.group i = some k → E.x i u () = 1) :
    E.SameLeads := E.sufficient h (E.hasIndicator (fun k u a => ⟨(),one k u a⟩))

/-- Use the untreated contrast weights themselves as outcomes. Failure
of span gives strict attenuation, even with no post outcomes at all. -/
theorem strictGap (h : D.Covered) (hs : D.Lead g s) (a : D.active g t)
    (bad : ¬ ∃ v : J → ℝ, ∀ i, D.group i = some g → ∑ j, D.x i t j * v j = 1) :
    D.estimate true g s (D.weights g s) < D.estimate false g s (D.weights g s) := by
  rw [D.fittedLead h hs true, D.untreated h hs, ← D.weighted]
  apply witness
  exact fun e => bad (D.constantNeeded h hs a (D.needSpan (D.inhabitedGroup h none) _ e))

end Schedule

end
end CausalEconometrics.Staggered
