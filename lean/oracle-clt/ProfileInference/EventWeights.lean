import ProfileInference.DIDObjective

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

variable {I B : Type} [Fintype I]

def innerRow (w y : I → ℝ) := ∑ i, w i * y i
def rss (y z : I → ℝ) := ∑ i, (y i - z i)^2
def minimizes (fit : B → I → ℝ) (y : I → ℝ) (b : B) :=
  ∀ c, rss y (fit b) ≤ rss y (fit c)

/-- A row contrast in the span of the regressors that extracts the desired coefficient. -/
structure Contrast (fit : B → I → ℝ) (target : B → ℝ) (w : I → ℝ) : Prop where
  feasible : ∀ b (a : ℝ), ∃ c, ∀ i, fit c i = fit b i + a*w i
  extract : ∀ b, innerRow w (fit b) = target b

theorem Contrast.coefficient {fit : B → I → ℝ} {target : B → ℝ} {w y : I → ℝ}
    (hw : Contrast fit target w) {b : B} (hb : minimizes fit y b) :
    target b = innerRow w y := by
  rw [← hw.extract b,← sub_eq_zero]
  apply ETWFE.quadratic (innerRow w w)
  intro a
  obtain ⟨c,hc⟩ := hw.feasible b (-a)
  have h : rss y (fit c) - rss y (fit b) =
      a^2 * innerRow w w - 2*a * (innerRow w (fit b) - innerRow w y) := by
    simp only [rss,innerRow,hc,mul_sub,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [← h]
  exact sub_nonneg.mpr (hb c)

theorem normalSuffices {fit : B → I → ℝ} {y : I → ℝ} {b : B}
    (h : ∀ c, innerRow (fit c - fit b) (y - fit b) = 0) : minimizes fit y b := by
  intro c
  have e : rss y (fit c) - rss y (fit b) =
      rss (fit c) (fit b) - 2 * innerRow (fit c - fit b) (y - fit b) := by
    simp only [rss,innerRow,Pi.sub_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h c,mul_zero,sub_zero] at e
  apply sub_nonneg.mp
  rw [e]
  exact sum_nonneg fun i _ => sq_nonneg _

variable {H : Type} [Fintype H] [DecidableEq H]

def regress (X : I → H → ℝ) (b : H → ℝ) (i : I) := ∑ h, X i h * b h

theorem calibrated {X : I → H → ℝ} {w : I → ℝ} {k : H} (v : H → ℝ)
    (hw : ∀ i, w i = regress X v i)
    (hX : ∀ h, innerRow w (fun i => X i h) = if h = k then 1 else 0) :
    Contrast (regress X) (fun b => b k) w := by
  constructor
  · intro b a
    refine ⟨fun h => b h + a*v h,fun i => ?_⟩
    rw [hw]
    simp only [regress,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun h _ => by ring
  · intro b
    simp only [innerRow,regress,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, ← show ∀ h, innerRow w (fun i => X i h) = ∑ i, w i * X i h
      from fun _ => rfl,hX]
    simp

end
end CausalEconometrics.DynamicDID
