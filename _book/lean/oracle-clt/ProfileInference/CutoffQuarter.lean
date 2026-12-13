import ProfileInference.CutoffFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

namespace Mortgage

def score (n : ℤ) : ℝ := n + 1/2
def quarter (n : ℤ) := (n + 3) % 4 + 1
def above (n : ℤ) : ℝ := if 0 ≤ n then 1 else 0
def adjustment (q : ℤ) : ℝ := if q = 4 then -1/4 else (q-1)/4

theorem duplicate (n : ℤ) (lo : -4 ≤ n) (hi : n < 4) :
    above n = (score n + 5/2)/4 - adjustment (quarter n) := by
  interval_cases n <;> norm_num [above,score,adjustment,quarter]

/-- A null direction in the model with calendar-quarter effects and
separate lines must have zero jump. There are k scores on each side. -/
def Identified (k : ℤ) : Prop :=
  ∀ (a b j d : ℝ) (g : ℤ → ℝ), (∀ n : ℤ, -k ≤ n → n < k →
    a + b*score n + (j + d*score n)*above n + g (quarter n) = 0) → j = 0

theorem threshold (k : ℤ) : Identified k ↔ 5 ≤ k := by
  constructor
  · intro h
    by_contra small
    have eq := h (-5/8) (-1/4) 1 0 adjustment (by
      intro n lo hi
      rw [duplicate n (by omega) (by omega)]
      ring)
    norm_num at eq
  · intro hk a b j d g h
    have l := h (-5) (by omega) (by omega)
    have i := h (-1) (by omega) (by omega)
    have m := h 0 (by omega) (by omega)
    have r := h 4 (by omega) (by omega)
    have f := h 3 (by omega) (by omega)
    norm_num [above,score,quarter] at l i m r f
    linarith

end Mortgage

end
end CausalEconometrics.Cutoff
