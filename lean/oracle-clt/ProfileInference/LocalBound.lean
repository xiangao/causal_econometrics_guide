import ProfileInference.LocalClip
import ProfileInference.LocalMoment

/-! Lower bound for the variance of the limiting distribution of a
regular estimator. Neither Gaussianity nor asymptotic linearity nor
convergence of its moments is required. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
variable {T : (Z → ℝ) → ℝ} {D : ℕ → Ω → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]
open scoped BoundedContinuousFunction

theorem limitComparison (a : Sample P μ U) (hs : Score μ s)
    (r : RegularAlong P U T D L s) {d : ℝ}
    (der : HasDerivAt (fun t => T (tilt s t)) d 0)
    (h : ℝ) (G : ℝ →ᵇ ℝ) (lip : ∀ x y, |G x - G y| ≤ |x-y|) :
    2*h*((∫ x, G (x+h*d) ∂L) - ∫ x, G x ∂L) ≤
      Real.exp (h^2*Var[s; μ]) - 1 + h^2*(∫ x, G x^2 ∂L) := by
  have left := ((r.movedMean der h G lip).sub (r.nullMean a hs G)).const_mul (2*h)
  have right := ((r.nullMean a hs (G*G)).const_mul (h^2)).const_add
    (Real.exp (h^2*Var[s; μ]) - 1)
  simp only [← sq] at right
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [localComparison a hs h] with n hn
  have mc : Measurable (centered D (T (fun _ => 1)) n) :=
    measurable_const.mul ((r.meas n).sub measurable_const)
  exact hn _ ((boundedTest G).comp mc)

/-- Truncate first, take n to infinity, and only then remove the cutoff.
The mean of the limiting error cancels between the two laws. -/
theorem localInequality (a : Sample P μ U) (hs : Score μ s)
    (r : RegularAlong P U T D L s) {d : ℝ}
    (der : HasDerivAt (fun t => T (tilt s t)) d 0)
    (i : MemLp id 2 L) (h : ℝ) :
    2*h*(h*d) ≤ Real.exp (h^2*Var[s; μ]) - 1 + h^2*Var[id; L] := by
  let m := ∫ x, x ∂L
  have il : Integrable id L := i.integrable (by norm_num)
  have ls := cutLimit m (h*d) il
  have lo := cutLimit m 0 il
  simp only [add_zero] at lo
  have eq : (∫ x, x+h*d-m ∂L) - (∫ x, x-m ∂L) = h*d := by
    have ix : Integrable (fun x => x) L := il
    erw [integral_sub (ix.add (integrable_const _)) (integrable_const _),
      integral_add ix (integrable_const _),integral_sub ix (integrable_const _)]
    simp
  have lim := (ls.sub lo).const_mul (2*h)
  rw [eq] at lim
  apply le_of_tendsto lim
  filter_upwards with k
  apply (limitComparison a hs r der h (cut m k) (clipLip m k)).trans
  have b := mul_le_mul_of_nonneg_left (cutSecond i k) (sq_nonneg h)
  exact add_le_add le_rfl b

/-- Take the local shift to zero after the sample size limit. -/
theorem infinitesimal {I d v : ℝ}
    (b : ∀ h : ℝ, 2*h*(h*d) ≤ Real.exp (h^2*I) - 1 + h^2*v) :
    2*d ≤ I + v := by
  have der : HasDerivAt (fun u : ℝ => Real.exp (u*I)) I 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const I).exp
  have lim := hasDerivAt_iff_tendsto_slope_zero.mp der
  have sq0 : Tendsto (fun h : ℝ => h^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 (0^2)) from tendsto_id.pow 2)
        (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact pow_ne_zero 2 (show h ≠ 0 from hh)
  apply ge_of_tendsto ((lim.comp sq0).add_const v)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ph : h ≠ 0 := hh
  simp only [Function.comp_apply,zero_add,zero_mul,Real.exp_zero,smul_eq_mul]
  field_simp
  apply (le_div_iff₀ (sq_pos_of_ne_zero ph)).mpr
  linarith only [b h]

/-- Regularity along the single path with score f suffices. -/
theorem Gradient.lowerBound (grad : Gradient μ T f) (a : Sample P μ U)
    (r : RegularAlong P U T D L f) (i : MemLp id 2 L) : Var[f; μ] ≤ Var[id; L] := by
  have der : HasDerivAt (fun t => T (tilt f t)) (Var[f; μ]) 0 := by
    rw [grad.toScore.variance]
    simpa only [sq] using grad.derivative f grad.toScore
  have le := infinitesimal (localInequality a grad.toScore r der i)
  linarith

theorem contrastLowerBound {X : Type*} [MeasurableSpace X] {δ : ℝ}
    {H : Population X μ δ} (J : Treated H) (pos : 0 < H.fraction)
    (a : Sample P μ U) (b c : ℝ)
    (r : Regular P μ U (fun w => b*att H w + c*ate J w) D L) (i : MemLp id 2 L) :
    Var[fun z => b*H.attIF z + c*J.ateIF z; μ] ≤ Var[id; L] := by
  have grad := (attGradient H pos).combine (ateGradient J) b c
  exact grad.lowerBound a (r _ grad.toScore) i

end
end CausalEconometrics.Efficiency
