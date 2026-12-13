import ProfileInference.RichIVValidity
import ProfileInference.RichIVProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open scoped RealInnerProductSpace
open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

abbrev Col (P : Measure Ω) := Lp ℝ 2 P

/-- The control space includes the intercept and uses only functions of X.
No restriction on the rank of the original list of controls is needed. -/
structure Controls {Ω : Type} (x : MeasurableSpace Ω) [MeasurableSpace Ω]
    {P : Measure Ω} (U : Submodule ℝ (Col P)) : Prop where
  one : ∃ c ∈ U, ⇑c =ᵐ[P] fun _ => (1:ℝ)
  versions : ∀ c ∈ U, ∃ g : Ω → ℝ, Measurable[x] g ∧ ⇑c =ᵐ[P] g

variable {U : Submodule ℝ (Col P)} [U.HasOrthogonalProjection]
  {z : Col P} {q : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem innerMoment {Y : Ω → ℝ} {y k : Col P} (hz : ⇑z =ᵐ[P] bit ∘ Z)
    (hk : ⇑k =ᵐ[P] q) (hy : ⇑y =ᵐ[P] Y) :
    ⟪z-k,y⟫ = moment P (residual Z q) Y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub z k,hz,hk,hy] with ω a b c d
  rw [Real.inner_apply,a,Pi.sub_apply,b,c,d]
  rfl

namespace Controls
variable (c : Controls x U) (a : Assignment P m Z p)
    (sub : x ≤ m) (px : Measurable[x] p) (hz : ⇑z =ᵐ[P] bit ∘ Z)
include c a sub px hz

theorem fittedVersion :
    ∃ q, Fit x m P Z p q ∧ ⇑(U.starProjection z) =ᵐ[P] q := by
  obtain ⟨q,mq,hq⟩ := c.versions _ (U.starProjection_apply_mem z)
  have iq := MemLp.ae_eq hq (Lp.memLp _)
  refine ⟨q,⟨a,sub,px,mq,iq,?_⟩,hq⟩
  obtain ⟨u,hu,eu⟩ := c.one
  have e := (U.mem_orthogonal' _).mp (orthMem U z) u hu
  rw [orth,innerMoment hz hq eu] at e
  have s := a.baseline (mq.mono sub le_rfl) (measurable_const (a := (1:ℝ))) iq
    (memLp_const _)
  unfold moment residual at e
  simpa using s.symm.trans e

omit px in
theorem richSpan (hq : ⇑(U.starProjection z) =ᵐ[P] q) :
    p =ᵐ[P] q ↔ a.pL2.toLp p ∈ U := by
  constructor
  · intro e
    have eq : a.pL2.toLp p = U.starProjection z :=
      Lp.ext (a.pL2.coeFn_toLp.trans (e.trans hq.symm))
    exact eq.symm ▸ U.starProjection_apply_mem z
  · intro hp
    have e : U.starProjection z = a.pL2.toLp p := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
      intro u hu
      obtain ⟨g,mg,hg⟩ := c.versions u hu
      have ig := MemLp.ae_eq hg (Lp.memLp _)
      rw [innerMoment hz a.pL2.coeFn_toLp hg]
      simpa [moment,residual] using a.baseline a.mp (mg.mono sub le_rfl) a.pL2 ig
    rw [e] at hq
    exact a.pL2.coeFn_toLp.symm.trans hq

end Controls

omit [IsProbabilityMeasure P] in
theorem tsls [(U ⊔ ℝ ∙ z : Submodule ℝ (Col P)).HasOrthogonalProjection]
    {W Y : Ω → ℝ} {w y : Col P}
    (hz : ⇑z =ᵐ[P] bit ∘ Z) (hq : ⇑(U.starProjection z) =ᵐ[P] q)
    (hw : ⇑w =ᵐ[P] W) (hy : ⇑y =ᵐ[P] Y)
    (rel : moment P (residual Z q) W ≠ 0) (b : ℝ) :
    Second U z w y b ↔ b = ratio P (residual Z q) W Y := by
  have e : ⟪orth U z,w⟫ = moment P (residual Z q) W := innerMoment hz hq hw
  rw [fwl U z w y (by rwa [e]),e,orth,innerMoment hz hq hy,ratio]

end
end CausalEconometrics.RichIV
