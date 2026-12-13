import ProfileInference.LocalShift

/-! Only the limiting law needs a finite second moment. Apply the
comparison to a fixed continuous truncation, then let its bound grow. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
open scoped BoundedContinuousFunction

def clip (m : ℝ) (k : ℕ) (x : ℝ) := max (min (x-m) k) (-k : ℝ)

theorem clipLip (m : ℝ) (k : ℕ) (x y : ℝ) :
    |clip m k x-clip m k y| ≤ |x-y| := by
  have t : LipschitzWith 1 (fun x : ℝ => x-m) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  have constant (c : ℝ) : LipschitzWith 1 (fun _ : ℝ => c) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have h := ((t.min (constant (k:ℝ))).max
    (constant (-(k:ℝ)))).dist_le_mul x y
  simpa [Real.dist_eq,clip] using h

def cut (m : ℝ) (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨clip m k,by unfold clip; fun_prop⟩ (2*k) (by
      intro x y
      have lo (z) : -(k:ℝ) ≤ clip m k z := le_max_right _ _
      have hi (z) : clip m k z ≤ k := max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      change dist (clip m k x) (clip m k y) ≤ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [lo x,lo y,hi x,hi y])

theorem cutBound (m : ℝ) (k : ℕ) (x : ℝ) : |cut m k x| ≤ |x-m| := by
  have zero : clip m k m = 0 := by simp [clip]
  simpa only [zero,sub_zero] using! clipLip m k x m

variable {L : Measure ℝ} [IsProbabilityMeasure L]

theorem cutLimit (m c : ℝ) (i : Integrable id L) :
    Tendsto (fun k => ∫ x, cut m k (x+c) ∂L) atTop (𝓝 (∫ x, x+c-m ∂L)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |x+c-m|)
  · intro k; exact ((cut m k).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · exact ((i.add (integrable_const _)).sub (integrable_const _)).abs
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact cutBound m k _
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x+c-m|)]
    with k hk
  change x+c-m = max (min (x+c-m) (k:ℝ)) (-(k:ℝ))
  rw [min_eq_left (le_trans (le_abs_self _) hk),max_eq_left (abs_le.mp hk).1]

theorem cutSecond (i : MemLp id 2 L) (k : ℕ) :
    (∫ x, (cut (∫ u, u ∂L) k x)^2 ∂L) ≤ Var[id; L] := by
  let m := ∫ u, u ∂L
  rw [variance_eq_integral i.aemeasurable]
  apply integral_mono (boundedTest (cut m k)).square ((i.sub (memLp_const m)).integrable_sq)
  intro x
  simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) (cutBound m k x) 2

end
end CausalEconometrics.Efficiency
