import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

def left (a c f h : ℝ) := min ((a-f)/(c-h)) ((a+f)/(c+h))
def right (a c f h : ℝ) := max ((a-f)/(c-h)) ((a+f)/(c+h))

/-- a,c are the observed reduced form and first stage. f,h are their
reshuffled counterparts. Absolute first-stage dominance suffices after
orienting both coefficients on the observed instrument so c is positive. -/
theorem comparison {a c f h : ℝ} (dom : |h| < c) (b : ℝ) :
    |a-b*c| ≤ |f-b*h| ↔ left a c f h ≤ b ∧ b ≤ right a c f h := by
  obtain ⟨l,r⟩ := abs_lt.mp dom
  have hm : 0 < c-h := by linarith
  have hp : 0 < c+h := by linarith
  have e : |a-b*c| ≤ |f-b*h| ↔
      (a-b*c-(f-b*h)) * (a-b*c+(f-b*h)) ≤ 0 := by
    rw [← sq_le_sq]
    constructor <;> intro u <;> nlinarith
  rw [e,mul_nonpos_iff,left,right,min_le_iff,le_max_iff,div_le_iff₀ hm,
    div_le_iff₀ hp,le_div_iff₀ hm,le_div_iff₀ hp]
  constructor
  · rintro (⟨s,t⟩|⟨s,t⟩)
    · exact ⟨Or.inr (by linarith),Or.inl (by linarith)⟩
    · exact ⟨Or.inl (by linarith),Or.inr (by linarith)⟩
  · rintro ⟨s|s,t|t⟩ <;> by_cases z : a-b*c-(f-b*h) ≤ 0 <;>
      by_cases y : a-b*c+(f-b*h) ≤ 0 <;> first | left; constructor <;> linarith | right; constructor <;> linarith

theorem center {a c f h : ℝ} (dom : |h| < c) :
    left a c f h ≤ a/c ∧ a/c ≤ right a c f h := by
  rw [← comparison dom,div_mul_cancel₀ a (ne_of_gt (lt_of_le_of_lt (abs_nonneg h) dom)),
    sub_self,abs_zero]
  exact abs_nonneg _

variable {J : Type} [Fintype J]
def hits (l r : J → ℝ) (b : ℝ) := univ.filter fun j => l j ≤ b ∧ b ≤ r j

/-- The kth smallest lower endpoint and kth largest upper endpoint.
Strict counts cover ties. -/
theorem endpoints (l r : J → ℝ) {k : ℕ} {m L R : ℝ}
    (core : ∀ j, l j ≤ m ∧ m ≤ r j)
    (lo : k ≤ (univ.filter fun j => l j ≤ L).card)
    (hi : k ≤ (univ.filter fun j => R ≤ r j).card)
    (low : (univ.filter fun j => l j < L).card < k)
    (high : (univ.filter fun j => R < r j).card < k) (b : ℝ) :
    k ≤ (hits l r b).card ↔ L ≤ b ∧ b ≤ R := by
  constructor
  · intro h
    constructor
    · by_contra! bad
      apply (not_lt_of_ge h)
      exact lt_of_le_of_lt (card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hj).2.1 bad⟩) low
    · by_contra! bad
      apply (not_lt_of_ge h)
      exact lt_of_le_of_lt (card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le bad (mem_filter.mp hj).2.2⟩) high
  · rintro ⟨u,v⟩
    rcases le_total b m with t|t
    · exact lo.trans (card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans u,t.trans (core j).2⟩)
    · exact hi.trans (card_le_card fun j hj =>
        mem_filter.mpr ⟨mem_univ _,(core j).1.trans t,v.trans (mem_filter.mp hj).2⟩)

theorem cutoff (n : ℕ) :
    (0.05 : ℝ) < (1 + n)/2000 ↔ 100 ≤ n := by
  constructor
  · intro h
    have t : (99 : ℝ) < n := by linarith
    have : 99 < n := by exact_mod_cast t
    omega
  · intro h
    have : (100 : ℝ) ≤ n := by exact_mod_cast h
    linarith

end
end CausalEconometrics.Redraw
