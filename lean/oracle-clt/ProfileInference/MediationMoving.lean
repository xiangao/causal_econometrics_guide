import ProfileInference.MediationOscillation

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Influence ATT Metric TopologicalSpace
variable {Z Ω T : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MetricSpace T]
  [SecondCountableTopology T] {P : Measure Z} {μ : Measure Ω} {U : ℕ → Ω → Z}
  {F : T → Z → ℝ} {b : T} {L : Z → ℝ}

def empirical (F : T → Z → ℝ) (U : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (c : T) :=
  scoreMean n (fun j => F c (U j ω))

namespace Local
variable (h : Local P F b L)
include h

omit [SecondCountableTopology T] in
theorem integrable : Integrable (F b) P := by
  apply h.finite.mono' (h.meas b).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact h.bound b (mem_closedBall_self zero_le_one) z

theorem near (data : Sample μ P U) {ε : ℝ} (e : 0 < ε) :
    ∃ r > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ c ∈ ball b r,
      |empirical F U n ω c - ∫ z, F b z ∂P| < ε := by
  obtain ⟨k,p⟩ := (h.mean.eventually_lt_const (half_pos e)).exists
  have q := BLP.Model.strong data (h.measurable k)
    ((h.finite.const_mul 2).mono' (h.measurable k).aestronglyMeasurable
      (Eventually.of_forall (h.dom k)))
  refine ⟨step k,stepPos k,?_⟩
  filter_upwards [q,BLP.Model.strong data (h.meas b) h.integrable] with ω l u
  filter_upwards [l.eventually_lt_const p,Metric.tendsto_nhds.mp u _ (half_pos e)] with n a v
  intro c hc
  have d : |empirical F U n ω c-empirical F U n ω b| < ε/2 := by
    apply (KM.meanBound _ _ _).trans_lt
    apply lt_of_le_of_lt _ a
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
      h.dominates k (U j ω) (ball_subset_closedBall hc)) (Nat.cast_nonneg _)
  apply (abs_sub_le _ (empirical F U n ω b) _).trans_lt
  rw [Real.dist_eq] at v
  exact (add_lt_add d v).trans_eq (add_halves _)

theorem moving (data : Sample μ P U) :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → T, Tendsto c atTop (𝓝 b) →
      Tendsto (fun n => empirical F U n ω (c n)) atTop (𝓝 (∫ z, F b z ∂P)) := by
  choose r p l using fun k => h.near data (stepPos k)
  filter_upwards [ae_all_iff.mpr l] with ω a
  intro c u
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt e
  filter_upwards [a k,u.eventually (ball_mem_nhds _ (p k))] with n v w
  rw [Real.dist_eq]
  exact (v _ w).trans hk

end Local

theorem positiveCompact (data : Sample μ P U) {S : Set T} (s : IsCompact S)
    (a : ∀ c ∈ S, ∃ g, Local P F c g) (u : ∀ c ∈ S, 0 < ∫ z, F c z ∂P)
    {e : ℕ → Ω → ℝ} (l : ∀ᵐ ω ∂μ, Tendsto (fun n => e n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ c ∈ S, e n ω < empirical F U n ω c := by
  have q (c : S) : ∃ r > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ v ∈ ball c.val r,
      e n ω < empirical F U n ω v := by
    obtain ⟨g,h⟩ := a c c.property
    have p := half_pos (u c c.property)
    obtain ⟨r,k,b⟩ := h.near data p
    refine ⟨r,k,?_⟩
    filter_upwards [b,l] with ω d t
    filter_upwards [d,t.eventually_lt_const p] with n i j
    intro v hv
    linarith [(abs_lt.mp (i v hv)).1]
  choose r p d using q
  obtain ⟨v,hv⟩ := s.elim_finite_subcover (fun c : S => ball c.val (r c))
    (fun _ => isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (p _)⟩)
  filter_upwards [(ae_ball_iff v.countable_toSet).mpr (fun c _ => d c)] with ω m
  filter_upwards [(eventually_all_finset v).mpr m] with n w
  intro x hx
  obtain ⟨c,hc,t⟩ := Set.mem_iUnion₂.mp (hv hx)
  exact w c hc x t

end
end CausalEconometrics.Mediation
