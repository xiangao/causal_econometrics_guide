import ProfileInference.StaggeredLeadCriterion
import ProfileInference.StaggeredCluster

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
open Classical Projection
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype J] (D : Schedule I T G J)
  {g : G} {s : T}

/-- A contrast of two dates in the never-treated group. -/
def control (s b : T) (c : Option G) (t : T) :=
  (if t = s then D.share none c else 0) - (if t = b then D.share none c else 0)

omit [Fintype J] in
theorem controlPair (s b : T) (y : I × T → ℝ) :
    pair (fun it => D.control s b (D.group it.1) it.2) y = D.change none s b y := by
  rw [pair, Fintype.sum_prod_type, ← D.groupChange]
  apply sum_congr rfl
  intro i _
  simp [control,sub_mul,ite_mul,sum_sub_distrib,mul_sub]

omit [Fintype T] in
theorem controlFit (s b : T) (all : Bool) (c : all = true → D.Constants) :
    ∃ p, D.reg all p = fun it => D.control s b (D.group it.1) it.2 := by
  cases all with
  | true => exact D.fillAll _ (D.allSpanned (c rfl) _)
  | false =>
    refine ⟨D.fill (D.control s b) 0, ?_⟩
    funext ⟨i,t⟩
    by_cases h : D.post (i,t)
    · rw [D.masked, ite_eq_left h]
      obtain ⟨k,hi,_⟩ := h
      simp [control,show D.group i = some k from hi,share]
    exact D.fillBefore _ _ _ i t h

theorem timeChange (h : D.Covered) (s b : T) (all : Bool) (c : all = true → D.Constants)
    (y : I × T → ℝ) :
    (ols (D.reg all) y).2.1 s - (ols (D.reg all) y).2.1 b = D.change none s b y := by
  rw [← D.controlPair, ← (exactIff _ _).mpr (D.controlFit s b all c) y, D.controlPair]
  symm
  apply D.constantChange h
  intro i hi
  rw [proj, D.never all _ hi, D.never all _ hi]
  ring

theorem exactLead (h : D.Covered) (hs : D.Lead g s) (all : Bool) (c : all = true → D.Constants)
    (y : I × T → ℝ) : D.estimate all g s y = pair (D.weights g s) y := by
  rw [D.weighted, ← D.untreated h hs]
  cases all with
  | false => rfl
  | true => exact D.sufficient h (c rfl) g s hs y

theorem loadings (h : D.Covered) (hs : D.Lead g s) (all : Bool) (c : all = true → D.Constants)
    (it : I × T) : loading (D.estimate all g s) it = D.weights g s it := by
  rw [loading, D.exactLead h hs all c]
  simp [pair, Pi.single_apply]

def score (all : Bool) (g : G) (s : T) (y : I × T → ℝ) (i : I) :=
  contribution (D.estimate all g s) (y - proj (D.reg all) y) i

theorem scoreFormula (h : D.Covered) (hs : D.Lead g s) (all : Bool) (c : all = true → D.Constants)
    (y : I × T → ℝ) (i : I) :
    D.score all g s y i = D.signedShare g (D.group i) *
      (y (i,s) - y (i,D.base g) - D.change (D.group i) s (D.base g) y) := by
  unfold score contribution
  simp_rw [D.loadings h hs all c]
  rw [D.unitPair]
  simp only [Pi.sub_apply, proj]
  cases hi : D.group i with
  | none =>
    rw [D.never all _ hi, D.never all _ hi, ← D.timeChange h _ _ all c]
    ring
  | some k =>
    by_cases e : k = g
    · subst k
      rw [D.before all _ hi hs, D.reference all _ hi]
      have l : (ols (D.reg all) y).2.2.1 g s = D.did g s y :=
        (D.exactLead h hs all c y).trans (D.weighted g s y)
      rw [l,did,← D.timeChange h _ _ all c]
      ring
    simp [signedShare,share,e]

theorem scoreEq (h : D.Covered) (c : D.Constants) (hs : D.Lead g s) (y : I × T → ℝ) :
    D.score true g s y = D.score false g s y := by
  funext i
  rw [D.scoreFormula h hs true (fun _ => c), D.scoreFormula h hs false (fun _ => c)]

theorem covarianceEq (h : D.Covered) (c : D.Constants) (hs : D.Lead g s)
    {k : G} {t : T} (ht : D.Lead k t) (y : I × T → ℝ) :
    (∑ i, D.score true g s y i * D.score true k t y i) =
      ∑ i, D.score false g s y i * D.score false k t y i := by
  rw [D.scoreEq h c hs, D.scoreEq h c ht]

end Schedule

end
end CausalEconometrics.Staggered
