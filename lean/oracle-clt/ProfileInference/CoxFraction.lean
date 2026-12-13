import ProfileInference.CoxBound

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

def mass (b : J → ℝ) (a : Z) := exp (lin (D.x a) b)
def fail (b : J → ℝ) (a : Z) := if D.event a then D.mass b a else 0
def active (b : J → ℝ) (t : ℝ) (a : Z) := if t ≤ D.y a then D.mass b a else 0
def risk [MeasurableSpace Z] (P : Measure Z) (b : J → ℝ) (t : ℝ) :=
  ∫ a, D.active b t a ∂P

theorem splitWeight (b : J → ℝ) (r : ℕ → ℝ) (i j : ℕ) :
    D.weight z r i b j =
      D.mass b (z j) - KM.count (D.y (z j)) (D.mass b (z j)) (D.y (z i)) false -
      r i * (KM.count (D.y (z j)) (D.fail b (z j)) (D.y (z i)) true -
        KM.count (D.y (z j)) (D.fail b (z j)) (D.y (z i)) false) := by
  simp only [weight,base,fail,mass,KM.count,Bool.false_eq_true,↓reduceIte]
  rcases lt_trichotomy (D.y (z i)) (D.y (z j)) with l|l|l
  · simp [l.le,l.not_ge,l.not_gt,l.ne']
  · rw [l]
    split_ifs <;> first | ring1 | grind
  simp [l,l.le,l.not_ge]

theorem splitDenom (b : J → ℝ) (r : ℕ → ℝ) (n i : ℕ) :
    D.denom z r n i b =
      scoreMean n (D.mass b ∘ z) -
      KM.empirical n (D.y ∘ z) (D.mass b ∘ z) (D.y (z i)) false -
      r i * (KM.empirical n (D.y ∘ z) (D.fail b ∘ z) (D.y (z i)) true -
        KM.empirical n (D.y ∘ z) (D.fail b ∘ z) (D.y (z i)) false) := by
  simp only [denom,KM.empirical,scoreMean,Function.comp_apply,splitWeight,
    sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc]

theorem fractionalError {a b u v x y t ε : ℝ}
    (p : 0 ≤ t) (q : t ≤ 1) (i : |a-x| ≤ ε) (j : |b-y| ≤ ε)
    (k : |u-v| ≤ 2*ε) : |a-b-t*(u-v)-(x-y)| ≤ 4*ε := by
  rw [abs_le] at i j k ⊢
  constructor <;> nlinarith

end Design

end
end CausalEconometrics.Cox
