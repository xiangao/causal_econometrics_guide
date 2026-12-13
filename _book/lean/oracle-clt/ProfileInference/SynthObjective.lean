import ProfileInference.SynthBlock

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

variable {I T : Type} [Fintype I] [Fintype T] (U : Axis I) (V : Axis T)

def loss (fe : Bool) (Y : Panel I T) (τ μ : ℝ) (a : I → ℝ) (b : T → ℝ) :=
  ∑ i, ∑ t, U.w i * V.w t *
    (Y i t - μ - (if fe then a i else 0) - b t - block U V i t * τ)^2

def fitUnit (fe : Bool) (Y : Panel I T) (τ : ℝ) (i : I) :=
  unit U V Y i - τ * (U.residual true i * V.offset fe)
def fitDate (Y : Panel I T) (τ : ℝ) (t : T) :=
  date U Y t - τ * (U.offset true * V.g t)

theorem split (fe : Bool) (Y : Panel I T) (τ μ : ℝ) (a : I → ℝ) (b : T → ℝ) :
    loss U V fe Y τ μ a b =
    ss U V (error U V fe Y τ) +
    ss U V (addFit fe (fun i => fitUnit U V fe Y τ i - a i)
      (fun t => fitDate U V Y τ t - μ - b t)) := by
  rw [← (errorBalanced U V fe Y τ).excess]
  unfold loss ss cross
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  rw [sq,← mul_assoc (U.w i * V.w t)]
  have e : Y i t - μ - (if fe then a i else 0) - b t - block U V i t * τ =
      error U V fe Y τ i t + addFit fe (fun j => fitUnit U V fe Y τ j - a j)
        (fun s => fitDate U V Y τ s - μ - b s) i t := by
    rw [blockSplit U V fe]
    cases fe <;> simp [error,resid,addFit,fitUnit,fitDate] <;> ring
  rw [e]

theorem achieve (fe : Bool) (Y : Panel I T) (τ : ℝ) :
    loss U V fe Y τ 0 (fitUnit U V fe Y τ) (fitDate U V Y τ) =
    ss U V (error U V fe Y τ) := by
  rw [split]
  simp [ss,cross,addFit]

theorem square (X Z : Panel I T) (τ : ℝ) :
    ss U V (fun i t => X i t - τ * Z i t) =
    ss U V X - 2 * τ * cross U V Z X + τ^2 * ss U V Z := by
  simp only [ss,cross,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def best (fe : Bool) (Y : Panel I T) :=
  ss U V (error U V fe Y (contrast U V fe Y))

theorem profile (fe : Bool) (Y : Panel I T) (τ : ℝ) :
    ss U V (error U V fe Y τ) =
    best U V fe Y + curvature U V fe * (τ - contrast U V fe Y)^2 := by
  unfold best error
  rw [square,square,scoreResidual,regNorm]
  ring

/-- The nuisance coefficients need not be unique, even on the positive-weight
support. The loss at every other treatment coefficient is strictly larger. -/
theorem lower (fe : Bool) (Y : Panel I T) (τ μ : ℝ) (a : I → ℝ) (b : T → ℝ) :
    best U V fe Y + curvature U V fe * (τ - contrast U V fe Y)^2 ≤
    loss U V fe Y τ μ a b := by
  rw [split,profile]
  exact le_add_of_nonneg_right (nonneg U V _)

def Minimizes (fe : Bool) (Y : Panel I T) (τ : ℝ) :=
  ∃ μ a b, ∀ (x m : ℝ) (u : I → ℝ) (v : T → ℝ),
    loss U V fe Y τ μ a b ≤ loss U V fe Y x m u v

theorem unique (fe : Bool) (Y : Panel I T) (τ : ℝ) :
    Minimizes U V fe Y τ ↔ τ = contrast U V fe Y := by
  constructor
  · rintro ⟨μ,a,b,h⟩
    have q := (lower U V fe Y τ μ a b).trans
      (h (contrast U V fe Y) 0 (fitUnit U V fe Y (contrast U V fe Y)) (fitDate U V Y (contrast U V fe Y)))
    rw [achieve] at q
    by_contra ne
    exact (not_lt_of_ge q) (lt_add_of_pos_right _ (mul_pos (curvaturePos U V fe)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))))
  · rintro rfl
    refine ⟨0,fitUnit U V fe Y (contrast U V fe Y),fitDate U V Y (contrast U V fe Y),fun x m u v => ?_⟩
    rw [achieve]
    exact (le_add_of_nonneg_right (mul_nonneg (curvaturePos U V fe).le
      (sq_nonneg _))).trans (lower U V fe Y x m u v)

end
end CausalEconometrics.Synthetic
