import ProfileInference.CoxIdentify

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

namespace Regular
variable (h : D.Regular P τ)
include h

variable {b : J → ℝ} {Λ : Measure ℝ} (law : D.Hazard P τ b Λ)
  (rank : D.Full P τ) (data : Sample μ P U)
  {η : ℕ → Ω → ℝ} (tol : ∀ᵐ ω ∂μ, Tendsto (fun n => η n ω) atTop (𝓝 0))
include law rank data tol

theorem separate (c : J → ℝ) (ne : c ≠ b) (ε : ℝ) :
    ∃ ρ > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ r, Valid r n → ∀ u ∈ Metric.ball c ρ,
      D.objective (fun i => U i ω) r n u <
        D.objective (fun i => U i ω) r n b - η n ω*ε := by
  let g := (D.value P b - D.value P c)/4
  have p : 0 < g := by unfold g; linarith [h.identify law rank c ne]
  obtain ⟨L,hl,l⟩ := h.neighborhood data c
  refine ⟨g/L,div_pos p hl,?_⟩
  filter_upwards [l,h.pointwise data b p,h.pointwise data c p,tol] with ω v i j k
  have z := k.mul_const ε
  rw [zero_mul] at z
  filter_upwards [v,i,j,z.eventually_lt_const p] with n hn a d t
  intro r hr u hu
  have m : L*dist u c < g := by
    rw [mul_comm]
    exact (lt_div_iff₀ hl).mp (Metric.mem_ball.mp hu)
  have e := (hn r hr u).trans_lt m
  have q : g*4 = D.value P b - D.value P c := by unfold g;ring
  linarith [(abs_le.mp (a r hr)).1,(abs_le.mp (d r hr)).2]

theorem sphere {ε : ℝ} (e : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ r, Valid r n → ∀ u ∈ Metric.sphere b ε,
      D.objective (fun i => U i ω) r n u <
        D.objective (fun i => U i ω) r n b - η n ω*ε := by
  have s (c : Metric.sphere b ε) := h.separate law rank data tol c.val
    (by intro l; have a := Metric.mem_sphere.mp c.property; rw [l,dist_self] at a; linarith) ε
  choose ρ p l using s
  obtain ⟨v,hv⟩ := (isCompact_sphere b ε).elim_finite_subcover
    (fun c : Metric.sphere b ε => Metric.ball c.val (ρ c)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (p _)⟩)
  filter_upwards [(ae_ball_iff v.countable_toSet).mpr (fun c _ => l c)] with ω a
  filter_upwards [(eventually_all_finset v).mpr a] with n hn
  intro r hr u hu
  obtain ⟨c,hc,k⟩ := Set.mem_iUnion₂.mp (hv hu)
  exact hn c hc r hr u k

end Regular
end Design

end
end CausalEconometrics.Cox
