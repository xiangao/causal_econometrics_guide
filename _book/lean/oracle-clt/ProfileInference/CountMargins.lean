import ProfileInference.CountSaturated

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Reference
variable {G T : Type} {C : Reference G T} {F : C.Fit}

def Fit.margin (F : C.Fit) (L : Family) (g : G) (t : T) :=
  L.mean (F.index (g,t)) - L.mean (F.cohort g + F.period t)

def predicted (C : Reference G T) (y : G × T → ℝ) (g : G) (t : T) :=
  y (g,C.base g) * y (C.never,t) / y (C.never,C.base g)

def odds (p : ℝ) := p / (1-p)

theorem oddsLogistic (z : ℝ) : odds (logistic z) = exp z := by
  unfold odds logistic
  field_simp
  ring

theorem unshifted (F : C.Fit) (g : G) (t : T) :
    exp (F.cohort g + F.period t) = C.predicted (fun k => exp (F.index k)) g t := by
  rw [← absentIndex,absent,exp_sub,exp_add]
  rfl

theorem ratio (F : C.Fit) (g : G) (t : T) :
    exp (F.cell g t) = exp (F.index (g,t)) / exp (F.cohort g + F.period t) := by
  rw [interaction,absentIndex,exp_sub]

theorem countScale (F : C.Fit) (g : G) (t : T) :
    F.margin poisson g t = exp (F.cohort g + F.period t) * (exp (F.cell g t) - 1) := by
  change exp (F.cohort g + F.period t + F.cell g t) - _ = _
  rw [exp_add (F.cohort g + F.period t),mul_sub,mul_one]
  rfl

theorem binaryScale (F : C.Fit) (g : G) (t : T) :
    exp (F.cell g t) =
      odds (logistic (F.index (g,t))) / odds (logistic (F.cohort g + F.period t)) := by
  rw [oddsLogistic,oddsLogistic,ratio]

theorem referenceZero (F : C.Fit) (L : Family) (g : G) :
    F.margin L g (C.base g) = 0 := by
  simp [Fit.margin,Fit.index,F.baseline]

variable [Fintype G] [Fintype T] {L : Family} {n y : G × T → ℝ}

theorem poissonCell (hn : ∀ k, 0 < n k) (h : F.Minimizes poisson n y) (g : G) (t : T) :
    F.margin poisson g t = y (g,t) - C.predicted y g t ∧
      exp (F.cell g t) = y (g,t) / C.predicted y g t := by
  have e : (fun k => exp (F.index k)) = y := funext ((fitsMeans hn).mp h)
  change exp (F.index (g,t)) - exp (F.cohort g + F.period t) = _ ∧ _
  rw [ratio,unshifted,e,show exp (F.index (g,t)) = y (g,t) from congrFun e _]
  exact ⟨rfl,rfl⟩

theorem binaryCell (hn : ∀ k, 0 < n k) (h : F.Minimizes bernoulli n y) (g : G) (t : T) :
    let q := C.predicted (fun k => odds (y k)) g t
    F.margin bernoulli g t = y (g,t) - q/(1+q) ∧
      exp (F.cell g t) = odds (y (g,t)) / q := by
  have e : ∀ k, logistic (F.index k) = y k := (fitsMeans hn).mp h
  have a : (fun k => exp (F.index k)) = fun k => odds (y k) :=
    funext fun k => by simp only [← e k,oddsLogistic]
  dsimp only
  change logistic (F.index (g,t)) - logistic (F.cohort g + F.period t) = _ ∧ _
  rw [binaryScale,e,oddsLogistic,logistic,unshifted,a]
  exact ⟨rfl,rfl⟩

/-- Index parallel trends and untreated reference observations are
needed only for the four means used by this contrast. -/
theorem identifies (hn : ∀ k, 0 < n k) (h : F.Minimizes L n y) (g : G) (t : T)
    (u : G × T → ℝ) (pt : u (g,t) = C.absent u g t)
    (base : y (g,C.base g) = L.mean (u (g,C.base g)))
    (now : y (C.never,t) = L.mean (u (C.never,t)))
    (thenRef : y (C.never,C.base g) = L.mean (u (C.never,C.base g))) :
    F.margin L g t = y (g,t) - L.mean (u (g,t)) := by
  have e := (fitsMeans hn).mp h
  rw [Fit.margin,e,← absentIndex,pt,absent,absent,
    L.inc.injective ((e _).trans base),L.inc.injective ((e _).trans now),
    L.inc.injective ((e _).trans thenRef)]

end Reference

end
end CausalEconometrics.NonlinearDID
