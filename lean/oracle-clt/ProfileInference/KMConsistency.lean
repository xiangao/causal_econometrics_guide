import ProfileInference.KMObserved

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open ATT Influence
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω} {T C : Measure ℝ}
  [IsProbabilityMeasure T] [IsProbabilityMeasure C]
  {X Y W : Z → ℝ} {U : ℕ → Ω → Z} {τ : ℝ}

def sample (X Y : Z → ℝ) (U : ℕ → Ω → Z) (v : ℕ → ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :=
  weighted (fun i => exitTime X Y (U i ω)) (fun i => status X Y (U i ω)) (fun i => v n i ω)

structure Learns (μ : Measure Ω) (U : ℕ → Ω → Z) (W : Z → ℝ) (v : ℕ → ℕ → Ω → ℝ) : Prop where
  positive : ∀ᵐ ω ∂μ, ∀ n i, i < n → 0 ≤ v n i ω
  error : ∀ᵐ ω ∂μ, Tendsto (fun n => deviation n (fun i => W (U i ω))
    (fun i => v n i ω)) atTop (𝓝 0)

/-- Uniform strong consistency, including the endpoint when censoring
has an atom there. No lower bound on event survival is imposed. -/
theorem consistency (data : Sample μ P U) (h : Model P T C X Y W) (p : 0 < pre C τ)
    {v : ℕ → ℕ → Ω → ℝ} (fit : Learns μ U W v) :
    ∀ᵐ ω ∂μ, Consistent (sample X Y U v ω) (F T) τ := by
  have m : Measurable (exitTime X Y) := h.time.min h.censor
  have total := BLP.Model.strong data h.weight h.int
  rw [h.total] at total
  have risk := uniformLaw data m h.weight h.int h.nonneg τ
  have obs := uniformLaw data m h.observedMeas (h.observedInt p)
    (fun z => mul_nonneg (h.nonneg z) (rewardBound p _).1) τ
  filter_upwards [fit.positive,fit.error,total,risk,obs] with ω hw he ht hr ho
  apply path (y := fun i => exitTime X Y (U i ω)) (event := fun i => status X Y (U i ω))
    (w := fun i => W (U i ω)) (v := fun n i => v n i ω)
    (G := follow C τ) (L := law P (exitTime X Y) W)
    (fun i => h.start (U i ω)) hw p (followBound C τ) _ ht hr _ he
  · intro t hx
    rw [follow,min_eq_left hx.2,h.risk]
  rw [rowMark C τ X Y W (fun i => U i ω)]
  intro ε hp
  filter_upwards [ho ε hp] with n hn
  intro u hu b
  rw [← h.observedLaw p hu.2 b]
  exact hn u hu b

theorem fixed (data : Sample μ P U) (h : Model P T C X Y W) (p : 0 < pre C τ) :
    ∀ᵐ ω ∂μ, Consistent (sample X Y U (fun _ i ω => W (U i ω)) ω) (F T) τ := by
  apply consistency data h p
  refine ⟨Eventually.of_forall (fun _ _ i _ => h.nonneg _),?_⟩
  filter_upwards with ω
  simp [deviation,scoreMean]

end
end CausalEconometrics.KM
