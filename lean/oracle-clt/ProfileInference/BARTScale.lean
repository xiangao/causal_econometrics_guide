import ProfileInference.BARTTransition

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

namespace Noise
variable (N : Noise) (n : ℕ)

/-- Resampling precision removes the old precision while leaving the
forest fixed. The two sides integrate against the same tilted law. -/
theorem scaleInvariant {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    (∫ t, kernel r t * (∫ x, f (x/(N.base+r)) ∂N.chi n) ∂N.reference n) =
      ∫ t, kernel r t * f t ∂N.reference n := by
  have : IsProbabilityMeasure (N.conditional n r) :=
    isProbabilityMeasure_gammaMeasure (N.shapePos n)
      (half_pos (add_pos_of_pos_of_nonneg N.basePos hr))
  rw [N.tilt n hr,N.tilt n hr,integral_const,probReal_univ,one_smul,N.chiDraw n hr]

theorem precisionOfSigma {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    1 / Real.sqrt ((N.base+r)/q) ^ 2 = q/(N.base+r) := by
  rw [Real.sq_sqrt (div_nonneg (add_nonneg N.basePos.le hr) hq.le),one_div,inv_div]

end Noise

namespace Block
variable {I S J : Type} [Fintype I] [Fintype J] (B : Block I S) (N : Noise)

def moveNoise (f : B.Joint J → ℝ) (p : B.Joint J) :=
  ∫ q, f (p.1,q/(N.base+B.rss p.1)) ∂N.chi (Fintype.card I)

theorem noiseValid {f : B.Joint J → ℝ} (h : Valid f) : Valid (B.moveNoise N f) := by
  let u := fun (p : B.Joint J) (q : ℝ) => f (p.1,q/(N.base+B.rss p.1))
  exact Valid.marginal (u := u) (h.comp
    (d := fun z : B.Joint J × ℝ => (z.1.1,z.2/(N.base+B.rss z.1.1))) (by fun_prop)) _

variable [Fintype S]

abbrev reference (J : Type) [Fintype J] :=
  (independent J B.treePrior).prod (N.reference (Fintype.card I))

def raw (f : B.Joint J → ℝ) := ∫ p, B.density p * f p ∂B.reference N J
def target (f : B.Joint J → ℝ) := B.raw N f / B.raw N (fun _ : B.Joint J => 1)

variable (p : ∑ s, B.mass s = 1)
include p

theorem rawPositive : 0 < B.raw N (fun _ : B.Joint J => 1) := by
  have := B.proper p
  have h : Valid (fun _ : B.Joint J => (1 : ℝ)) :=
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have g := B.validDensity.mul h
  rw [raw,integral_pos_iff_support_of_nonneg (fun a => (g.range a).1) (g.integrable _)]
  have e : Function.support (fun a : B.Joint J => B.density a * 1) = Set.univ := by
    ext a
    simp [Function.mem_support,density,Noise.kernel,Real.exp_ne_zero]
  rw [e,measure_univ]
  exact zero_lt_one

theorem normalizedTarget : B.target N (fun _ : B.Joint J => 1) = 1 :=
  div_self (B.rawPositive (J := J) N p).ne'

theorem rawNoise {f : B.Joint J → ℝ} (h : Valid f) :
    B.raw N (B.moveNoise N f) = B.raw N f := by
  have := B.proper p
  unfold raw reference
  rw [integral_prod _ ((B.validDensity.mul (B.noiseValid N h)).integrable _),
      integral_prod (fun a => B.density a * f a) ((B.validDensity.mul h).integrable _)]
  apply integral_congr_ae
  filter_upwards with x
  exact N.scaleInvariant (Fintype.card I) (B.rssNonneg x) (fun t => f (x,t))

/-- The original Gaussian likelihood including the precision power
gives exactly the same normalized target as the bounded density. -/
def original (f : B.Joint J → ℝ) :=
  ∫ x, ∫ t, t ^ ((Fintype.card I : ℝ)/2) * (B.density (x,t) * f (x,t))
    ∂gammaMeasure (N.ν/2) (N.base/2) ∂independent J B.treePrior

theorem restore {f : B.Joint J → ℝ} (h : Valid f) :
    B.original N f = N.multiplier (Fintype.card I) * B.raw N f := by
  have := B.proper p
  unfold original raw reference
  rw [integral_prod _ ((B.validDensity.mul h).integrable _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact N.absorb (Fintype.card I) (fun t => B.density (x,t) * f (x,t))

theorem originalTarget {f : B.Joint J → ℝ} (h : Valid f) :
    B.original N f / B.original N (fun _ : B.Joint J => 1) = B.target N f := by
  rw [B.restore N p h,B.restore N p ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩,
    mul_div_mul_left _ _ (N.multiplierPos _).ne']
  rfl

end Block

end
end CausalEconometrics.BART
