import ProfileInference.MediationRoot

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
  {Ξ T S : Type} [MeasurableSpace Ξ] [MetricSpace T] [MetricSpace S]
  [SecondCountableTopology T] [SecondCountableTopology S] {μ : Measure Ξ}
  {U : ℕ → Ξ → Ω} {q : T → Ω → ℝ} {w : S → Ω → ℝ}
  {a : T} {b : S} {L : Ω → ℝ}
open Metric ATT

structure Predict (G : MeasurableSpace Ω) (q : T → Ω → ℝ) : Prop where
  meas : ∀ c, Measurable[G] (q c)
  cont : ∀ x, Continuous (fun c => q c x)
  lower : ∀ c x, 0 ≤ q c x
  upper : ∀ c x, q c x ≤ 1

structure Weight (G : MeasurableSpace Ω) (w : S → Ω → ℝ) (b : S) (L : Ω → ℝ) : Prop where
  meas : ∀ c, Measurable[G] (w c)
  cont : ∀ x, Continuous (fun c => w c x)
  bound : ∀ c ∈ closedBall b 1, ∀ x, |w c x| ≤ L x

def corrected (A B : Set Ω) (Y : Ω → ℝ) (q : T → Ω → ℝ) (w : S → Ω → ℝ)
    (p : T × S) := augment (A ∩ B) Y (q p.1) (w p.2)

omit [SecondCountableTopology T] [SecondCountableTopology S] in
theorem Predict.regular (g : Predict G q) (sub : G ≤ m) (a : T) :
    Local P q a (fun _ => 1) := by
  refine ⟨fun c => (g.meas c).mono sub le_rfl,g.cont,?_,integrable_const _⟩
  intro c _ x
  rw [abs_of_nonneg (g.lower c x)]
  exact g.upper _ _

namespace Cell
variable (h : Cell P G A B Y V) (g : Predict G q) (u : Weight G w b L)
  (my : Measurable Y) (y : ∀ x, Y x ∈ Set.Icc 0 1) (i : Integrable L P)
include h g u my y i

omit [SecondCountableTopology T] [SecondCountableTopology S] in
theorem regular (a : T) : Local P (corrected A B Y q w) (a,b) (fun x => 1+L x) := by
  refine ⟨?_,?_,?_,(integrable_const _).add i⟩
  · intro c
    have v := (g.meas c.1).mono h.sub le_rfl
    exact v.add (((u.meas c.2).mono h.sub le_rfl).mul
      ((my.sub v).indicator (h.arm.inter h.med)))
  · intro x
    by_cases p : x ∈ A ∩ B
    · simp only [corrected,augment,Pi.add_apply,Pi.mul_apply,Set.indicator_of_mem p,Pi.sub_apply]
      exact ((g.cont x).comp continuous_fst).add (((u.cont x).comp continuous_snd).mul
        (continuous_const.sub ((g.cont x).comp continuous_fst)))
    simp only [corrected,augment,Pi.add_apply,Pi.mul_apply,Set.indicator_of_notMem p,mul_zero,add_zero]
    exact (g.cont x).comp continuous_fst
  intro c hc x
  have r := mem_closedBall.mp hc
  rw [Prod.dist_eq] at r
  have pw := u.bound c.2 (mem_closedBall.mpr (max_le_iff.mp r).2) x
  have p : |(A ∩ B).indicator (Y-q c.1) x| ≤ 1 := by
    by_cases k : x ∈ A ∩ B
    · rw [Set.indicator_of_mem k,Pi.sub_apply,abs_le]
      constructor <;> linarith [g.lower c.1 x,g.upper c.1 x,(y x).1,(y x).2]
    simp [k]
  rw [corrected,augment,Pi.add_apply,Pi.mul_apply]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (g.lower _ _)]
  exact add_le_add (g.upper _ _) ((mul_le_of_le_one_right (abs_nonneg _) p).trans pw)

theorem convergence (data : Sample μ P U)
    {c : ℕ → Ξ → T} {r : ℕ → Ξ → S}
    (v : ∀ᵐ ω ∂μ, Tendsto (fun n => c n ω) atTop (𝓝 a))
    (t : ∀ᵐ ω ∂μ, Tendsto (fun n => r n ω) atTop (𝓝 b))
    (correct : ∀ᵐ x ∂P, q a x = outcome P G A B Y x ∨ w b x * joint P G A B x = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empirical (corrected A B Y q w) U n ω (c n ω,r n ω))
      atTop (𝓝 (∫ x, V x ∂P)) := by
  have l := h.regular g u my y i a
  have j := (g.regular (P := P) h.sub a).integrable
  have z := l.integrable.sub j
  simp only [corrected,augment,add_sub_cancel_left] at z
  rw [← h.robust (g.meas a) j (u.meas b) z correct]
  filter_upwards [l.moving data,v,t] with ω e f k
  exact e _ (f.prodMk_nhds k)

end Cell

end
end CausalEconometrics.Mediation
