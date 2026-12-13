import ProfileInference.BARTEvidence

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {I J P : Type}

/-- Leaves have unique labels in the serialized tree. Ties at a cut
go to the right. Predictor zero in the chapter is binary treatment. -/
inductive Tree (P J : Type)
  | tip (j : J)
  | node (variableId : P) (cut : ℝ) (left right : Tree P J)

def Tree.route (x : P → ℝ) : Tree P J → J
  | .tip j => j
  | .node p c l r => if x p < c then l.route x else r.route x

def Tree.avoids (d : P) : Tree P J → Prop
  | .tip _ => True
  | .node p _ l r => p ≠ d ∧ l.avoids d ∧ r.avoids d

theorem Tree.sameLeaf (t : Tree P J) {d : P} (h : t.avoids d)
    {x y : P → ℝ} (e : ∀ p, p ≠ d → x p = y p) : t.route x = t.route y := by
  induction t with
  | tip => rfl
  | node p c l r hl hr =>
    obtain ⟨hp,h₁,h₂⟩ := h
    rw [route,route,e p hp,hl h₁,hr h₂]

structure Data (I : Type) where
  r : I → ℝ
  w : I → ℝ
  v : ℝ
  priorPos : 0 < v
  obsPos : ∀ i, 0 < w i

namespace Data
variable [Fintype I] [DecidableEq J] (D : Data I) (g : I → J)

def units (j : J) := Finset.univ.filter (fun i => g i = j)

def leaf (j : J) := stats D.v D.priorPos D.w D.r (fun i => (D.obsPos i).le) (units g j)

def valid := ∀ j, 5 ≤ (units g j).card

theorem precisionPositive (h : valid g) (j : J) : 0 < (D.leaf g j).b := by
  have h₁ := h j
  exact Finset.sum_pos (fun i _ => D.obsPos i)
    (Finset.card_pos.mp (by omega : 0 < (units g j).card))

theorem packageDraw (h : valid g) (j : J) (z : ℝ) :
    let L := D.leaf g j
    L.b * (L.M / L.b) / (1/L.v+L.b) + z / Real.sqrt (1/L.v+L.b) = L.draw z := by
  intro L
  exact congrArg (fun a => a + z / Real.sqrt L.precision)
    (L.meanForm (D.precisionPositive g h j))

def kernel (f : I → ℝ) := ∏ i, Real.exp (-(D.w i)*(D.r i - f i)^2/2)

theorem kernelPos (f : I → ℝ) : 0 < D.kernel f :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

variable [Fintype J]

theorem treeLikelihood (x : J → ℝ) :
    likelihood (D.leaf g) x = D.kernel (x ∘ g) / D.kernel 0 := by
  unfold likelihood kernel
  rw [← Finset.prod_div_distrib,← Finset.prod_fiberwise Finset.univ g]
  apply Finset.prod_congr rfl
  intro j _
  rw [leaf,leafLikelihood]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Function.comp_apply,Pi.zero_apply,sub_zero,(Finset.mem_filter.mp hi).2]

theorem integratedKernel :
    ∫ x, D.kernel (x ∘ g) ∂prior (D.leaf g) = D.kernel 0 * evidence (D.leaf g) := by
  have h : ∀ x, D.kernel (x ∘ g) = D.kernel 0 * likelihood (D.leaf g) x := by
    intro x
    rw [treeLikelihood,mul_div_cancel₀ _ (D.kernelPos 0).ne']
  simp_rw [h]
  rw [integral_const_mul,integratedTree]

end Data

end
end CausalEconometrics.BART
