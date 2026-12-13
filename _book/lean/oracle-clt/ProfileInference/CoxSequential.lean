import ProfileInference.CoxCapital

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : ℕ → Ω → ℝ} {B : Ω → ℝ}

open Efficiency
omit [IsProbabilityMeasure P] in
theorem Centered.mul (a : Centered P n X B) (u : ℝ) :
    Centered P n (fun i ω => u * X i ω) (fun ω => |u| * B ω) := by
  refine ⟨fun i h => (a.mx i h).const_mul _,a.mb.const_mul _,?_,?_⟩
  · filter_upwards [a.control] with ω k
    intro i l
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (k i l) (abs_nonneg _)
  intro i hi
  obtain ⟨H,b,g,e⟩ := a.history i hi
  refine ⟨H,b.const_mul _,fun j l => (g j l).const_mul _,?_⟩
  intro f mf p
  let original : MeasurableSpace Ω := m
  simp_rw [Complex.ofReal_mul,mul_left_comm (f _) (u:ℂ),integral_const_mul,e f mf p,mul_zero]

theorem characteristic (S : ℕ → Ω → ℝ) (u v : ℝ) (p : 0 ≤ v)
    (ms : ∀ n, Measurable (S n)) (Y : ℕ → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ)
    (c : ∀ n, Centered P n (Y n) (C n))
    (s : ∀ᵐ ω ∂P, ∀ n, ∑ i ∈ range n, Y n i ω = u * S n ω)
    (small : ∀ᵐ ω ∂P, Tendsto (fun n => C n ω) atTop (𝓝 0))
    (var : ∀ᵐ ω ∂P, Tendsto (fun n => energy (fun i => Y n i ω) n) atTop (𝓝 v)) :
    Tendsto (fun n => charFun (P.map (S n)) u) atTop (𝓝 (scale v)) := by
  let K := v+1
  have hp : 0 ≤ K := by unfold K;linarith
  let A n := account (Y n) (C n) K n
  have j (n) : Integrable (A n) P := (c n).accountInt le_rfl hp
  let f n ω := wave u (S n ω) - A n ω * scale v
  have l : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    filter_upwards [s,small,var,ae_all_iff.mpr (fun n => (c n).control)] with ω eq b a h
    have k := balance (x := fun n i => Y n i ω) (b := fun n => C n ω)
      h b a (show v < K by unfold K; linarith)
    apply k.congr
    intro n
    simp only [f,A,account,eq,wave,one_mul]
  have r : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 1 + Real.exp ((K+1)/2) * ‖scale v‖)
      (fun n => ((waveInt u (ms n)).sub ((j n).mul_const _)).aestronglyMeasurable)
      (integrable_const _) ?_ l
    intro n
    filter_upwards [(c n).accountBound le_rfl hp] with ω e
    apply norm_sub_le_of_le (waveNorm _ _).le
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  rw [integral_zero] at r
  apply (show Tendsto _ _ (𝓝 (scale v)) by simpa using r.add_const (scale v)).congr
  intro n
  rw [waveMap u (ms n)]
  unfold f A
  rw [integral_sub (waveInt u (ms n)) ((j n).mul_const _),integral_mul_const,
    (c n).mean hp,one_mul,sub_add_cancel]

end Sequential

end
end CausalEconometrics.Cox
