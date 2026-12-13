import ProfileInference.BartikControls

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Industry loadings may be random. With fixed shock weights, each
valid share is sufficient in combination with validity of the others. -/
theorem expectedDot (g : Vec K) {A : Ω → Vec K} {a : Vec K}
    (int : ∀ k, Integrable (fun ω => A ω k) P)
    (mean : ∀ k, (∫ ω, A ω k ∂P) = a k) :
    (∫ ω, ⟪g,A ω⟫ ∂P) = ⟪g,a⟫ := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  rw [integral_finsetSum _ (fun k _ => (int k).const_mul _)]
  simp_rw [integral_const_mul,mean]

theorem shareMoment (U : Space L) (s : Ω → K → Vec L) (u : Ω → Vec L)
    (int : ∀ k, Integrable (fun ω => loading U (s ω) (u ω) k) P)
    {a : Vec K} (mean : ∀ k, (∫ ω, loading U (s ω) (u ω) k ∂P) = a k) (g : Vec K) :
    (∫ ω, score U (s ω) g (u ω) ∂P) = ⟪g,a⟫ := by
  simp_rw [collapse]
  rw [← expectedDot (P := P) (A := fun ω => loading U (s ω) (u ω)) g int mean]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

theorem allWeights (a : Vec K) : (∀ g : Vec K, ⟪g,a⟫ = 0) ↔ a = 0 := by
  exact ⟨fun h => inner_self_eq_zero.mp (h a),fun h => by simp [h]⟩

/-- Under the shock design, the regional quantities are held fixed.
Only the exposure of the shock mean must be absorbed. -/
theorem shockMoment (U : Space L) (s : K → Vec L) (u : Vec L)
    {g : Ω → Vec K} {m : Vec K} (int : ∀ k, Integrable (fun ω => g ω k) P)
    (mean : ∀ k, (∫ ω, g ω k ∂P) = m k) :
    (∫ ω, score U s (g ω) u ∂P) = score U s m u := by
  simp_rw [collapse]
  exact expectedDot _ int mean

theorem shockCriterion (U : Space L) (s : K → Vec L) {g : Ω → Vec K} {m : Vec K}
    (int : ∀ k, Integrable (fun ω => g ω k) P)
    (mean : ∀ k, (∫ ω, g ω k ∂P) = m k) :
    (∀ u, (∫ ω, score U s (g ω) u ∂P) = 0) ↔ instrument s m ∈ U := by
  simp_rw [shockMoment U s _ int mean]
  constructor
  · intro h
    have e := h (orth U (instrument s m))
    rw [score,inner_self_eq_zero,orth,sub_eq_zero] at e
    exact e.symm ▸ U.starProjection_apply_mem _
  · exact fun h u => scoreZero U s h u

/-- A population moment, not the mean of a random IV ratio. -/
theorem identify {D E R : Ω → ℝ} {β : ℝ} (id : ∀ ω, R ω = β * D ω + E ω)
    (d : Integrable D P) (e : Integrable E P) (valid : (∫ ω, E ω ∂P) = 0)
    (stage : (∫ ω, D ω ∂P) ≠ 0) (b : ℝ) :
    (∫ ω, R ω - b*D ω ∂P) = 0 ↔ b = β := by
  simp_rw [id]
  have i : Integrable (fun ω => β * D ω + E ω) P := (d.const_mul β).add e
  rw [integral_sub i (d.const_mul b),
    integral_add (d.const_mul _) e,integral_const_mul,integral_const_mul,valid,
    add_zero,sub_eq_zero,mul_left_inj' stage,eq_comm]

end
end CausalEconometrics.Bartik
