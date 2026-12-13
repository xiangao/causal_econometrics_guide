import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

/-- Event time -1 is normalized to zero. Coordinate 0 of post is
entry. The free effects at coordinates 1 through H are nuisance parameters. -/
structure Study where
  lead : ℝ
  post : ℕ → ℝ
  H : ℕ
  sd : ℕ → ℝ
  positive : ∀ n ≤ H, 0 < sd n
  largest : ℝ
  bound : ∀ n ≤ H, sd n ≤ largest
  attained : ∃ n ≤ H, sd n = largest

namespace Study
variable (D : Study)
def center := D.lead + D.post 0
abbrev scale := D.sd 0

theorem scalePos : 0 < D.scale := D.positive 0 (Nat.zero_le _)
theorem maxPos : 0 < D.largest := D.scalePos.trans_le (D.bound 0 (Nat.zero_le _))

def violation (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => D.lead
  | 1 => 0
  | n+2 => D.post n - τ n

def curvature (τ : ℕ → ℝ) (n : ℕ) :=
  D.violation τ n - 2 * D.violation τ (n+1) + D.violation τ (n+2)

def feasible (M θ η : ℝ) : Prop :=
  ∃ τ : ℕ → ℝ, τ 0 = θ ∧ ∀ n ≤ D.H, |D.curvature τ n| ≤ M + η * D.sd n

theorem first (τ : ℕ → ℝ) : D.curvature τ 0 = D.center - τ 0 := by
  simp [curvature,violation,center]
  ring

def continuation (θ : ℝ) (n : ℕ) := D.post n - (n+1 : ℝ) * (D.post 0 - θ)

theorem starts (θ : ℝ) : D.continuation θ 0 = θ := by simp [continuation]

theorem later (θ : ℝ) (n : ℕ) : D.curvature (D.continuation θ) (n+1) = 0 := by
  cases n <;> simp [curvature,violation,continuation] <;> ring

/-- The first row is fixed. Straight-line continuation from the reference
date and the proposed entry violation makes all subsequent rows zero. -/
theorem eliminate (M θ η : ℝ) :
    D.feasible M θ η ↔ |D.center - θ| ≤ M + η * D.scale ∧
      ∀ n ≤ D.H, 0 ≤ M + η * D.sd n := by
  constructor
  · rintro ⟨τ,e,h⟩
    refine ⟨?_,fun n hn => (abs_nonneg _).trans (h n hn)⟩
    simpa only [D.first,e] using h 0 (Nat.zero_le _)
  · rintro ⟨h,b⟩
    refine ⟨D.continuation θ, D.starts θ, fun n hn => ?_⟩
    cases n with
    | zero => rwa [D.first,D.starts]
    | succ n => rw [D.later,abs_zero]; exact b _ hn

theorem sharp {M : ℝ} (h : 0 ≤ M) (θ : ℝ) :
    D.feasible M θ 0 ↔ θ ∈ Set.Icc (D.center - M) (D.center + M) := by
  simp only [eliminate, zero_mul, add_zero, h, implies_true, and_true, abs_le, Set.mem_Icc]
  constructor <;> intro e <;> constructor <;> linarith

theorem floorIff {M : ℝ} (h : 0 ≤ M) (η : ℝ) :
    (∀ n ≤ D.H, 0 ≤ M + η * D.sd n) ↔ -M / D.largest ≤ η := by
  rw [div_le_iff₀ D.maxPos]
  constructor
  · obtain ⟨n,hn,e⟩ := D.attained
    intro f
    have k := f n hn
    rw [e] at k
    linarith
  · intro b n hn
    rcases le_total 0 η with e|e
    · exact add_nonneg h (mul_nonneg e (D.positive _ hn).le)
    · linarith [mul_le_mul_of_nonpos_left (D.bound _ hn) e]

def statistic (M θ : ℝ) := max ((|D.center - θ| - M) / D.scale) (-M / D.largest)

theorem solve {M : ℝ} (h : 0 ≤ M) (θ η : ℝ) :
    D.feasible M θ η ↔ D.statistic M θ ≤ η := by
  rw [D.eliminate, D.floorIff h, statistic, max_le_iff, div_le_iff₀ D.scalePos]
  constructor <;> intro e <;> exact ⟨by linarith [e.1],e.2⟩

theorem minimum {M : ℝ} (h : 0 ≤ M) (θ : ℝ) :
    IsLeast {η | D.feasible M θ η} (D.statistic M θ) :=
  ⟨(D.solve h _ _).mpr le_rfl, fun _ e => (D.solve h _ _).mp e⟩

theorem zeroBias (θ : ℝ) : D.statistic 0 θ = |D.center - θ| / D.scale := by
  simp only [statistic, sub_zero, neg_zero, zero_div]
  exact max_eq_left (div_nonneg (abs_nonneg _) D.scalePos.le)

theorem invert {M c : ℝ} (h : 0 ≤ M) (hc : 0 ≤ c) (θ : ℝ) :
    D.statistic M θ ≤ c ↔ |D.center - θ| ≤ M + D.scale * c := by
  have neg := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) D.maxPos.le
  rw [statistic,max_le_iff, and_iff_left (neg.trans hc),div_le_iff₀ D.scalePos]
  constructor <;> intro e <;> linarith

end Study

end
end CausalEconometrics.Honest
