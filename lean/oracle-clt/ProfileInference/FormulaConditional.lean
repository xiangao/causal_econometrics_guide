import ProfileInference.FormulaSpace

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

open RichIV
variable {Ω : Type} {w g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

abbrev info {Ω : Type} (w : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) := lpMeas ℝ ℝ w 2 P

omit [IsProbabilityMeasure P] in
theorem nested (sub : w ≤ g) : info w P ≤ info g P := by
  intro f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (AEStronglyMeasurable.mono sub (mem_lpMeas_iff_aestronglyMeasurable.mp hf))

variable [hw : Fact (w ≤ m)] [hg : Fact (g ≤ m)]

theorem projection (x : Lp ℝ 2 P) :
    ⇑((info w P).starProjection x) =ᵐ[P] P[⇑x | w] := by
  have t := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hw.out (Lp.memLp x)
  rw [Lp.toLp_coeFn] at t
  exact t

theorem formulaMean (x : Lp ℝ 2 P) :
    ⇑(gain (info w P) (info g P) x) =ᵐ[P] P[⇑x | g] - P[⇑x | w] := by
  exact (Lp.coeFn_sub _ _).trans ((projection x).sub (projection x))

theorem exogeneity (sub : w ≤ g) (u : Lp ℝ 2 P) :
    P[⇑u | g] =ᵐ[P] P[⇑u | w] ↔
    ∀ z, admissible (info w P) (info g P) z → (∫ ω, z ω * u ω ∂P) = 0 := by
  have e := every (nested (P := P) sub) u
  simp only [L2.inner_def,Real.inner_apply] at e
  have eq : P[⇑u | g] =ᵐ[P] P[⇑u | w] ↔
      (info g P).starProjection u = (info w P).starProjection u := by
    have a := projection (w := w) u
    have b := projection (w := g) u
    exact ⟨fun h => Lp.ext (b.trans (h.trans a.symm)),
      fun h => b.symm.trans (by rw [h]; exact a)⟩
  rw [eq,← e]

theorem raw {z u : Lp ℝ 2 P}
    (hz : AEStronglyMeasurable[g] z P) (h : P[⇑u | g] =ᵐ[P] P[⇑u | w]) :
    (∫ ω, z ω * u ω ∂P) = ∫ ω, P[⇑z | w] ω * P[⇑u | w] ω ∂P := by
  have a : z ∈ info g P := mem_lpMeas_iff_aestronglyMeasurable.mpr hz
  have b : (info g P).starProjection u = (info w P).starProjection u :=
    Lp.ext ((projection u).trans (h.trans (projection u).symm))
  have e := omitted a b
  simp only [L2.inner_def,Real.inner_apply] at e
  rw [e]
  apply integral_congr_ae
  filter_upwards [projection (w := w) z,projection (w := w) u] with ω f t
  rw [f,t]

end
end CausalEconometrics.Formula
