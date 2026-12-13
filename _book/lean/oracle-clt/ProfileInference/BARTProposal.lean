import ProfileInference.BARTJoint

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

/-- Common prior and likelihood factors from unaffected nodes are
collected in rest. The split rule probability appears in both the
prior and the grow proposal. -/
structure Edge where
  parent : Leaf
  left : Leaf
  right : Leaf
  rest : ℝ
  rule : ℝ
  grow : ℝ
  stopL : ℝ
  stopR : ℝ
  birth : ℝ
  death : ℝ
  pos : 0 < rest
  splitPos : 0 < rule
  gpos : 0 < grow
  glt : grow < 1
  lp : 0 < stopL
  rp : 0 < stopR
  bp : 0 < birth
  dp : 0 < death

namespace Edge
variable (E : Edge)
def small := E.rest * (1-E.grow) * E.parent.factor
def big := E.rest * E.grow * E.rule * E.stopL * E.stopR * E.left.factor * E.right.factor
def proposalRatio := E.grow*E.stopL*E.stopR*E.death / ((1-E.grow)*E.birth)
def logBayes := E.left.logFactor + E.right.logFactor - E.parent.logFactor

theorem proposalPos : 0 < E.proposalRatio :=
  div_pos (mul_pos (mul_pos (mul_pos E.gpos E.lp) E.rp) E.dp)
    (mul_pos (sub_pos.mpr E.glt) E.bp)

theorem logRatio :
    Real.exp (Real.log E.proposalRatio + E.logBayes) =
      E.big * E.death / (E.small * (E.birth * E.rule)) := by
  rw [Real.exp_add,Real.exp_log E.proposalPos,logBayes,Real.exp_sub,Real.exp_add,
    big,small,proposalRatio]
  have a := E.pos
  have b := E.splitPos
  have c := E.bp
  have d := sub_pos.mpr E.glt
  unfold Leaf.factor
  field_simp

theorem reverseRatio :
    Real.exp (Real.log (1/E.proposalRatio) - E.logBayes) =
      E.small * (E.birth * E.rule) / (E.big * E.death) := by
  rw [one_div,Real.log_inv,show -Real.log E.proposalRatio - E.logBayes = -(Real.log E.proposalRatio + E.logBayes) by ring,Real.exp_neg,E.logRatio,inv_div]

variable {S : Type} [Fintype S] {Q : Proposal S} {w : S → ℝ} {i j : S}

theorem birthMove (p : ∀ s, 0 < w s) (x : w i = E.small) (y : w j = E.big)
    (b : Q.q i j = E.birth * E.rule) (d : Q.q j i = E.death) :
    Q.move w i j = Q.q i j * min 1 (Real.exp (Real.log E.proposalRatio + E.logBayes)) := by
  rw [Q.ratio w p (show 0 < Q.q i j by rw [b]; exact mul_pos E.bp E.splitPos),
    x,y,b,d,E.logRatio]

theorem deathMove (p : ∀ s, 0 < w s) (x : w i = E.small) (y : w j = E.big)
    (b : Q.q i j = E.birth * E.rule) (d : Q.q j i = E.death) :
    Q.move w j i = Q.q j i * min 1 (Real.exp (Real.log (1/E.proposalRatio) - E.logBayes)) := by
  rw [Q.ratio w p (show 0 < Q.q j i by rw [d]; exact E.dp),x,y,b,d,E.reverseRatio]

end Edge

variable {I : Type}

theorem splitStats (v : ℝ) (hv : 0 < v) (w r : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset I) (p : I → Prop) [DecidablePred p] :
    let l := stats v hv w r hw (s.filter p)
    let u := stats v hv w r hw (s.filter (fun i => ¬p i))
    let a := stats v hv w r hw s
    l.b + u.b = a.b ∧ l.M + u.M = a.M :=
  ⟨Finset.sum_filter_add_sum_filter_not s p w,
    Finset.sum_filter_add_sum_filter_not s p (fun i => w i*r i)⟩

end
end CausalEconometrics.BART
