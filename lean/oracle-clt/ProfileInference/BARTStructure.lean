import ProfileInference.BARTProposal

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

/-- Default nonsparse sampler, on trees with a splittable leaf.
For an exhausted predictor use one dummy cut and return none. -/
structure Menu where
  bots : ℕ
  features : ℕ
  cherries : ℕ
  cuts : Fin bots → Fin features → ℕ
  available : 0 < bots
  predictors : 0 < features
  choices : ∀ i j, 0 < cuts i j

namespace Menu
variable (M : Menu)

abbrev Grow := Σ i, Σ j, Fin (M.cuts i j)
abbrev Action := M.Grow ⊕ Fin M.cherries

def pb : ℝ := if M.cherries = 0 then 1 else 1/2
def birth := M.pb / M.bots
def rule (a : M.Grow) := 1 / ((M.features:ℝ) * M.cuts a.1 a.2.1)
def death := (1-M.pb) / M.cherries
def prob : M.Action → ℝ
  | .inl a => M.birth * M.rule a
  | .inr _ => M.death

theorem nonneg (a : M.Action) : 0 ≤ M.prob a := by
  cases a
  · simp only [prob,birth,pb,rule]
    split <;> positivity
  simp only [prob,death,pb]
  apply div_nonneg _ (Nat.cast_nonneg _)
  split <;> norm_num

theorem growSum : ∑ a : M.Grow, M.prob (.inl a) = M.pb := by
  have h (i : Fin M.bots) (j : Fin M.features) :
      ∑ k : Fin (M.cuts i j), M.prob (.inl ⟨i,j,k⟩) = M.birth / M.features := by
    have := M.choices i j
    have := M.predictors
    simp only [prob,rule,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have := M.available
  have := M.predictors
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma,h]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,birth]
  field_simp

theorem probabilities : ∑ a, M.prob a = 1 := by
  rw [Fintype.sum_sum_type,M.growSum]
  simp only [prob,death,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : M.cherries = 0
  · simp [pb,h]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
  ring

end Menu

variable {S : Type} [Fintype S] [DecidableEq S] (M : S → Menu)
  (dest : ∀ s, (M s).Action → Option S)

def proposed (s t : S) := ∑ a, if dest s a = some t then (M s).prob a else 0

omit [Fintype S] in
theorem uniqueProposal {s t : S} (a : (M s).Action)
    (h : ∀ b, dest s b = some t ↔ b = a) : proposed M dest s t = (M s).prob a := by
  rw [proposed,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp [h]
  intro b _ hb
  simp [h,hb]

theorem proposalBudget (s : S) :
    (∑ t, proposed M dest s t) + ∑ a, (if dest s a = none then (M s).prob a else 0) = 1 := by
  unfold proposed
  rw [Finset.sum_comm,← Finset.sum_add_distrib,← (M s).probabilities]
  apply Finset.sum_congr rfl
  intro a _
  cases h : dest s a <;> simp

def sampler : Proposal S where
  q := proposed M dest
  nonneg s t := Finset.sum_nonneg fun a _ => by
    split
    · exact (M s).nonneg _
    exact le_rfl
  budget s := by
    have e := proposalBudget M dest s
    rw [← e]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro a _
    split
    · exact (M s).nonneg _
    exact le_rfl

/-- Reject a proposed split if either child would have fewer than
five observations. The lost proposal mass remains on the diagonal. -/
def admissible (l r : ℕ) (s : S) : Option S :=
  if 5 ≤ l ∧ 5 ≤ r then some s else none

omit [Fintype S] [DecidableEq S] in
theorem smallChild {l r : ℕ} (h : l < 5 ∨ r < 5) (s : S) :
    admissible l r s = none := by
  simp [admissible,show ¬(5 ≤ l ∧ 5 ≤ r) by omega]

variable {I : Type} [Fintype I] (B : Block I S)

theorem treeUpdateInvariant (f : B.Test) (m : ∀ s, Measurable (f s)) :
    B.expectation (B.next (sampler M dest) f) = B.expectation f :=
  B.blockInvariant _ f m

end
end CausalEconometrics.BART
