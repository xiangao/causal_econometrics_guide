import ProfileInference.CountProfile

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Reference
variable {G T : Type} {C : Reference G T} {F : C.Fit}
variable {I : Type} [Fintype I]

def shift (v : I → ℝ) := log ((∑ i, exp (v i)) / Fintype.card I)

def Fit.collapse (F : C.Fit) (u : G → I → ℝ) : C.Fit :=
  {F with cohort := fun g => shift (u g) + F.cohort g}

def Fit.unitMargin (F : C.Fit) (u : G → I → ℝ) (g : G) (t : T) :=
  (∑ i, (exp (u g i + F.index (g,t)) -
    exp (u g i + (F.cohort g + F.period t)))) / Fintype.card I

variable [Nonempty I]

theorem averageExp (v : I → ℝ) (z : ℝ) :
    (∑ i, exp (v i + z)) / Fintype.card I = exp (shift v + z) := by
  have s : 0 < ∑ i, exp (v i) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  simp only [exp_add,← sum_mul,shift,exp_log (by positivity :
    0 < (∑ i, exp (v i)) / Fintype.card I)]
  ring

theorem averageMargin (F : C.Fit) (u : G → I → ℝ) (g : G) (t : T) :
    F.unitMargin u g t = (F.collapse u).margin poisson g t := by
  rw [Fit.unitMargin,sum_sub_distrib,sub_div,averageExp,averageExp]
  simp only [Fit.margin,Fit.collapse,Fit.index,poisson,add_assoc]

variable [Fintype G] [Fintype T] {Y : G → I → T → ℝ} {u : G → I → ℝ}

def observed (Y : G → I → T → ℝ) (k : G × T) :=
  (∑ i, Y k.1 i k.2) / Fintype.card I

theorem collapseFit (h : F.UnitOptimal Y u) {n : G × T → ℝ} (hn : ∀ k, 0 < n k) :
    (F.collapse u).Minimizes poisson n (observed Y) := by
  apply (fitsMeans hn).mpr
  rintro ⟨g,t⟩
  have e := Unit.column (unitBlocks.mp h g) t
  change exp (((shift (u g) + F.cohort g) + F.period t) + F.cell g t) =
    (∑ i, Y g i t) / Fintype.card I
  rw [← e,averageExp]
  simp [Fit.index,add_assoc]

/-- This equivalence is special to the exponential link and to a
balanced panel with the full set of free leads and lags. -/
theorem sameEffects (h : F.UnitOptimal Y u) {n : G × T → ℝ} (hn : ∀ k, 0 < n k)
    {Z : C.Fit} (hz : Z.Minimizes poisson n (observed Y)) (g : G) (t : T) :
    F.cell g t = Z.cell g t ∧ F.unitMargin u g t = Z.margin poisson g t := by
  have k := collapseFit h hn
  have e := uniqueIndex hn k hz
  have eq := interaction (F.collapse u) g t
  rw [e,← interaction] at eq
  exact ⟨eq,(averageMargin F u g t).trans
    (((poissonCell hn k g t).1).trans (poissonCell hn hz g t).1.symm)⟩

end Reference

end
end CausalEconometrics.NonlinearDID
