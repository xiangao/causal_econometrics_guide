import ProfileInference.DIDAdjustment

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def units (D : Design I) : Design I := {D with individual := true}

def level (N : ℕ) (r : Panel I) (i : I) := before (fun j => r j i) N

def Fit.toUnit (F : D.Fit) (y : Panel I) : D.units.Fit where
  a := F.a + level D.N (y-F.pred)
  b := F.b
  d := F.d
  intercept h := by cases h
  time := F.time
  cell := F.cell
  zero := F.zero

theorem levelMoment (h : F.Optimal y) {w : I → ℝ} (hw : Within D.g D.x w) :
    ∑ i, w i * level D.N (y-F.pred) i = 0 := by
  let L : D.Fit := ⟨w,0,0,fun _ => hw,fun _ => affineZero _,
    fun _ => (affineZero _).within _,by simp⟩
  have e := Fit.normal h L
  simp only [L,pair,applyRow,Fit.pred,Pi.zero_apply,add_zero] at e
  simp only [level,before,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm,e,zero_div]

omit [Fintype I] in
theorem demean (N : ℕ) (r : Panel I) (hn : 0 < N) (i : I) :
    ∑ t ∈ range N, (r t i - level N r i) = 0 := by
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,level,before,
    mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0),sub_self]

omit [Fintype I] in
theorem unitResidual (F : D.Fit) (y : Panel I) :
    y - (F.toUnit y).pred = (y-F.pred) - fun _ => level D.N (y-F.pred) := by
  ext t i
  simp only [Fit.toUnit,Fit.pred,Pi.sub_apply,Pi.add_apply]
  ring

/-- Adding one intercept per unit only requires adding the unit
mean of the original residuals. The cell coefficients can stay fixed. -/
theorem unitFit (h : F.Optimal y) (hn : 0 < D.N) :
    (F.toUnit y).Optimal y := by
  rw [Fit.optimalIff,unitResidual]
  intro Z
  let L : D.Fit := ⟨0,Z.b,Z.d,fun _ => (affineZero _).within _,Z.time,Z.cell,Z.zero⟩
  let r := y-F.pred
  have hl (t : ℕ) : Within D.g D.x (L.pred t) := by
    have k := ((Z.time t).within D.g).addScale (Z.cell t) 1
    change Within D.g D.x (fun i => (0 : ℝ) + Z.b t i + Z.d t i)
    simpa [units,Pi.add_def] using k
  have e : Z.pred = (fun _ => Z.a) + L.pred := by
    ext t i
    simp [L,Fit.pred,add_assoc]
  rw [e]
  change pair D.N _ (r - fun _ => level D.N r) = 0
  have a : pair D.N (fun _ => Z.a) (r - fun _ => level D.N r) = 0 := by
    unfold pair applyRow
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (demean _ _ hn _)
  have b : pair D.N L.pred (fun _ => level D.N r) = 0 :=
    sum_eq_zero fun t _ => levelMoment h (hl t)
  have c : pair D.N L.pred r = 0 := Fit.normal h L
  simp only [pair,applyRow,Pi.add_apply,add_mul,sum_add_distrib] at a ⊢
  rw [a,zero_add]
  simp only [pair,applyRow,Pi.sub_apply,mul_sub,sum_sub_distrib] at b c ⊢
  rw [c,b,sub_zero]

end Design

end
end CausalEconometrics.ETWFE
