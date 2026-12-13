import ProfileInference.EntropySandwich

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Regression
open IPWRA (gram rowMap)
open ProfileInference (predictor)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p : I → ℝ}

/-- Half the distance between the two evaluations in WeightIt 2.0.0.
The package coefficient is the negative of the tilt coefficient. -/
def width (ε b : ℝ) := max (|b| *ε) ε / 2

def difference (x : I → J → ℝ) (ε : ℝ) (b : J → ℝ) (i : I) (j : J) :=
  let t := width ε (b j)
  (Real.exp (t*x i j) - Real.exp (-(t*x i j))) / (2*t)

omit [Fintype I] [Fintype J] in
theorem widthPos {ε : ℝ} (pos : 0 < ε) (b : ℝ) : 0 < width ε b :=
  half_pos (pos.trans_le (le_max_right _ _))

omit [Fintype I] [Fintype J] in
theorem differenceContinuous (x : I → J → ℝ) {ε : ℝ} (pos : 0 < ε) :
    Continuous (difference x ε) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  have sm : Continuous (fun b : J → ℝ => width ε (b j)) := by unfold width; fun_prop
  have f := sm.mul (continuous_const (y := x i j))
  exact ((Real.continuous_exp.comp f).sub (Real.continuous_exp.comp f.neg)).div
    (continuous_const.mul sm) (fun b => (mul_pos two_pos (widthPos pos (b j))).ne')

omit [Fintype I] in
theorem centeredWeight [DecidableEq J] (x : I → J → ℝ) (ε : ℝ) (b : J → ℝ) (i : I) (j : J) :
    let t := width ε (b j)
    (odds x (b + Pi.single j t) i - odds x (b - Pi.single j t) i) / (2*t) =
      odds x b i * difference x ε b i j := by
  intro t
  have eq : predictor x (b + Pi.single j t) i = predictor x b i + t*x i j := by
    simp [predictor,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]
  have sub : predictor x (b - Pi.single j t) i = predictor x b i + -(t*x i j) := by
    rw [← sub_eq_add_neg]
    simp [predictor,sub_mul,Finset.sum_sub_distrib,Pi.single_apply,ite_mul]
  unfold odds
  rw [eq,sub,Real.exp_add,Real.exp_add,← mul_sub,mul_div_assoc]
  rfl

variable {E : Type*} [TopologicalSpace E] {v : E} {q : E → I → ℝ}
    {c : E → Fit J} {D : E → I → J → ℝ}

theorem leverContinuous {t u : E → I → ℝ} (st : ContinuousAt t v) (su : ContinuousAt u v)
    (rank : (gram x (u v)).IsInvertible) :
    ContinuousAt (fun z => lever x (t z) (u z)) v := by
  have g : ContinuousAt (fun z => gram x (u z)) v := by
    apply tendsto_finsetSum
    intro i _
    exact (continuousAt_pi.mp su i).smul continuousAt_const
  have m : ContinuousAt (fun z => columns x (t z)) v := by
    apply continuousAt_pi.mpr
    intro j
    apply tendsto_finsetSum
    intro i _
    exact continuousAt_const.mul (continuousAt_pi.mp st i)
  exact ((rank.contDiffAt_map_inverse (n := 1)).continuousAt.comp (f := fun z => gram x (u z)) g).clm_apply m

theorem correctionContinuous {t u : E → I → ℝ} {b : E → J → ℝ} (y : I → ℝ)
    (st : ContinuousAt t v) (su : ContinuousAt u v) (sb : ContinuousAt b v)
    (sd : ContinuousAt D v) (rank : (gram x (u v)).IsInvertible)
    (inv : (cross (D v) x (u v)).IsInvertible) :
    ContinuousAt (fun z => correction x (D z) (t z) (u z) y (b z)) v := by
  have l := leverContinuous st su rank
  have g : ContinuousAt (fun z => cross (D z) x (u z)) v := by
    apply tendsto_finsetSum
    intro i _
    have di : ContinuousAt (fun z => rowMap (D z i)) v := by
      apply tendsto_finsetSum
      intro j _
      exact (continuousAt_pi.mp (continuousAt_pi.mp sd i) j).smul continuousAt_const
    have right : ContinuousAt (fun z => (rowMap (D z i)).smulRight (x i)) v :=
      ((ContinuousLinearMap.smulRightL ℝ (J → ℝ) (J → ℝ)).continuous.continuousAt.comp
        (f := fun z => rowMap (D z i)) di).clm_apply continuousAt_const
    exact (continuousAt_pi.mp su i).smul right
  apply ((inv.contDiffAt_map_inverse (n := 1)).continuousAt.comp (f := fun z => cross (D z) x (u z)) g).clm_apply
  apply continuousAt_pi.mpr
  intro j
  apply tendsto_finsetSum
  intro i _
  have pred (f : E → J → ℝ) (h : ContinuousAt f v) :
      ContinuousAt (fun z => predictor x (f z) i) v := by
    apply tendsto_finsetSum
    intro k _
    exact (continuousAt_pi.mp h k).mul continuousAt_const
  exact (continuousAt_pi.mp (continuousAt_pi.mp sd i) j).mul
    (((continuousAt_pi.mp su i).mul (continuousAt_const.sub (pred b sb))).mul (pred _ l))

theorem sandwichContinuous (y : I → ℝ) (full : Bool) (sq : ContinuousAt q v)
    (sc : ContinuousAt c v) (sd : ContinuousAt D v) (mass : 0 < share a (q v))
    (rt : (gram x (treatedMass a (q v))).IsInvertible)
    (rc : (gram x (controlMass x a (q v) (c v).1)).IsInvertible)
    (rb : (cross (D v) x (controlMass x a (q v) (c v).1)).IsInvertible) :
    ContinuousAt (fun z => sandwich full x (D z) a y (q z) (c z)) v := by
  have st : ContinuousAt (fun z => treatedMass a (q z)) v :=
    continuousAt_pi.mpr fun i => (continuousAt_pi.mp sq i).mul continuousAt_const
  have sw (i) : ContinuousAt (fun z => (1-a i)*odds x (c z).1 i) v :=
    continuousAt_const.mul ((oddsSmooth x i).continuous.continuousAt.comp sc.fst)
  have su : ContinuousAt (fun z => controlMass x a (q z) (c z).1) v :=
    continuousAt_pi.mpr fun i => ((continuousAt_pi.mp sq i).mul continuousAt_const).mul
      ((oddsSmooth x i).continuous.continuousAt.comp sc.fst)
  have lt := leverContinuous st st rt
  have lc := leverContinuous st su rc
  have dc := correctionContinuous y st su sc.snd.snd sd rc rb
  have den : ContinuousAt (fun z => share a (q z)) v := by
    apply tendsto_finsetSum
    intro i _
    exact continuousAt_pi.mp st i
  have pred {f : E → J → ℝ} (h : ContinuousAt f v) (i) :
      ContinuousAt (fun z => predictor x (f z) i) v := by
    apply tendsto_finsetSum
    intro k _
    exact (continuousAt_pi.mp h k).mul continuousAt_const
  have avg : ContinuousAt (fun z => targetMean x a (q z) (c z)) v := by
    apply ContinuousAt.div _ den mass.ne'
    apply tendsto_finsetSum
    intro i _
    exact (continuousAt_pi.mp st i).mul ((pred sc.snd.fst i).sub (pred sc.snd.snd i))
  apply tendsto_finsetSum
  intro i _
  apply (continuousAt_pi.mp sq i).mul
  apply ContinuousAt.pow
  apply ContinuousAt.div _ den mass.ne'
  have tr := ((continuousAt_const (y := a i)).mul ((continuousAt_const (y := y i)).sub
    (pred sc.snd.fst i))).mul (pred lt i)
  have co := ((sw i).mul ((continuousAt_const (y := y i)).sub (pred sc.snd.snd i))).mul (pred lc i)
  apply ((tr.sub co).add (((sw i).sub continuousAt_const).mul (pred dc i))).add
  cases full
  · exact continuousAt_const
  exact continuousAt_const.mul (((pred sc.snd.fst i).sub (pred sc.snd.snd i)).sub avg)

end
end CausalEconometrics.Entropy.Joint
