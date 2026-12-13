import ProfileInference.MediationInterval

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

open ATT Gates
open LMTP (Rows ProductRate)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem addCells {I : Type} (s : Finset I) (f : I → Rows Ω)
    (h : ∀ i, Small P (f i)) :
    Small P (fun n j t => ∑ i ∈ s, f i n j t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have zero : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)
    simp only [sum_empty]
    refine ⟨fun _ _ => measurable_const,?_,?_⟩
    · unfold scale; simpa [avg,Influence.scoreMean] using zero
    · unfold square; simpa [Influence.scoreMean] using zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

/-- For one arm and one subject take the conditional law at their
baseline and the nuisance fits used for this row. -/
structure Inputs (Z M : Type) where
  q : Z → ℝ
  qFit : Z → ℝ
  t : M → ℝ
  j : Z → M → ℝ
  b : Z → M → ℝ
  f : Z → M → ℝ
  w : Z → M → ℝ
  k : Z → ℝ
  v : ℝ
  ra : ℝ
  rc : ℝ

namespace Inputs
variable (l : Inputs Z M)
def drift := corrected l.q l.qFit l.t l.j l.b l.f l.w l.k l.v l.ra l.rc - mix l.q l.t l.b
def dy (z : Z) (i : M) := l.ra*l.j z i*l.w z i-l.q z*l.t i
def db (z : Z) (i : M) := l.b z i-l.f z i
def dz (z : Z) := l.q z-l.qFit z
def du (z : Z) := l.ra*l.k z-u l.t l.f z
def dg := l.rc-1
def dv := mix l.qFit l.t l.f-l.v

theorem split :
    l.drift = (∑ z, ∑ i, l.dy z i*l.db z i) + (∑ z, l.dz z*l.du z) + l.dg*l.dv :=
  remainder _ _ _ _ _ _ _ _ _ _ _

variable (f : ℕ → ℕ → Ω → Inputs Z M)

structure Rates (P : Measure Ω) : Prop where
  response : ∀ z i, ProductRate P (fun n j t => (f n j t).dy z i) (fun n j t => (f n j t).db z i)
  history : ∀ z, ProductRate P (fun n j t => (f n j t).dz z) (fun n j t => (f n j t).du z)
  mediator : ProductRate P (fun n j t => (f n j t).dg) (fun n j t => (f n j t).dv)

theorem negligible (h : Rates f P) :
    Small P (fun n j t => (f n j t).drift) := by
  simp only [split]
  exact ((addCells univ _ (fun z => addCells univ _ (fun i => (h.response z i).small))).add
    (addCells univ _ (fun z => (h.history z).small))).add h.mediator.small

end Inputs
end Intervention

end
end CausalEconometrics.Mediation
