import ProfileInference.LTMLEProject

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

variable {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]

structure Stable (r : ℝ → Z → ℝ) : Prop where
  meas : ∀ t, Measurable (r t)
  bound : ∃ M > 0, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, |r t z| ≤ M
  limit : ∀ z, Tendsto (fun t => r t z) (𝓝 0) (𝓝 1)

theorem neighborhood {f : Z → ℝ} (h : Test f) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, 1/2 < tilt f t z ∧ tilt f t z < 2 := by
  obtain ⟨M,p,b⟩ := h.bound
  have lim : Tendsto (fun t : ℝ => |t| *M) (𝓝 0) (𝓝 (|0| *M)) :=
    tendsto_id.abs.mul_const _
  filter_upwards [lim.eventually_lt_const (by norm_num : |(0:ℝ)| *M < 1/2)] with t ht
  intro z
  have k : |t*f z| < 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (b z) (abs_nonneg _)).trans_lt ht
  unfold tilt
  constructor <;> linarith [(abs_lt.mp k).1,(abs_lt.mp k).2]

def ratio (f g : Z → ℝ) (t : ℝ) (z : Z) := tilt f t z / tilt g t z

theorem stableRatio {f g : Z → ℝ} (hf : Test f) (hg : Test g) : Stable (ratio f g) := by
  refine ⟨fun t => (hf.tilted t).meas.div (hg.tilted t).meas,⟨4,by norm_num,?_⟩,?_⟩
  · filter_upwards [neighborhood hf,neighborhood hg] with t i j
    intro z
    have a := i z
    have b := j z
    have p : 0 < tilt g t z := by linarith
    rw [ratio,abs_of_pos (div_pos (by linarith) p),div_le_iff₀ p]
    linarith
  intro z
  have one (x : ℝ) : Tendsto (fun t : ℝ => 1+t*x) (𝓝 0) (𝓝 1) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const x).const_add 1
  simpa only [div_one] using! (one (f z)).div (one (g z)) one_ne_zero

theorem Stable.pull {r : ℝ → Z → ℝ} (h : Stable r) {u : W → Z} (m : Measurable u) :
    Stable (fun t z => r t (u z)) := by
  obtain ⟨M,p,b⟩ := h.bound
  exact ⟨fun t => (h.meas t).comp m,⟨M,p,b.mono fun _ e z => e (u z)⟩,fun z => h.limit _⟩

theorem Stable.mul {r s : ℝ → Z → ℝ} (h : Stable r) (g : Stable s) :
    Stable (fun t z => r t z * s t z) := by
  obtain ⟨M,p,b⟩ := h.bound
  obtain ⟨N,q,c⟩ := g.bound
  refine ⟨fun t => (h.meas _).mul (g.meas _),⟨M*N,mul_pos p q,?_⟩,
    fun z => by simpa using (h.limit z).mul (g.limit z)⟩
  filter_upwards [b,c] with t i j
  intro z
  rw [abs_mul]
  exact mul_le_mul (i z) (j z) (abs_nonneg _) p.le

end
end CausalEconometrics.LTMLE
