import ProfileInference.CountFamily

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

/-- Each adopting cohort omits one date, usually its last untreated
date. The never-treated cohort omits every interaction. -/
structure Reference (G T : Type) where
  never : G
  base : G → T

namespace Reference
variable {G T : Type}

structure Fit (C : Reference G T) where
  cohort : G → ℝ
  period : T → ℝ
  cell : G → T → ℝ
  control : ∀ t, cell C.never t = 0
  baseline : ∀ g, cell g (C.base g) = 0

variable {C : Reference G T}

def Fit.index (F : C.Fit) (k : G × T) :=
  F.cohort k.1 + F.period k.2 + F.cell k.1 k.2

def absent (C : Reference G T) (z : G × T → ℝ) (g : G) (t : T) :=
  z (g,C.base g) + z (C.never,t) - z (C.never,C.base g)

def encode (C : Reference G T) (z : G × T → ℝ) : C.Fit where
  cohort g := z (g,C.base g) - z (C.never,C.base g)
  period t := z (C.never,t)
  cell g t := z (g,t) - C.absent z g t
  control t := by unfold absent; ring
  baseline g := by unfold absent; ring

theorem saturated (C : Reference G T) (z : G × T → ℝ) : (C.encode z).index = z := by
  ext k
  simp only [Fit.index,encode,absent,Prod.mk.eta]
  ring

theorem absentIndex (F : C.Fit) (g : G) (t : T) :
    C.absent F.index g t = F.cohort g + F.period t := by
  simp only [absent,Fit.index,F.baseline,F.control]
  ring

theorem interaction (F : C.Fit) (g : G) (t : T) :
    F.cell g t = F.index (g,t) - C.absent F.index g t := by
  rw [absentIndex,Fit.index]
  simp

variable [Fintype G] [Fintype T] {L : Family} {n y : G × T → ℝ}

def objective (L : Family) (n y z : G × T → ℝ) :=
  ∑ k, n k * L.loss (y k) (z k)

def Fit.Minimizes (F : C.Fit) (L : Family) (n y : G × T → ℝ) :=
  ∀ Z : C.Fit, objective L n y F.index ≤ objective L n y Z.index

theorem observationLoss {I : Type} [Fintype I] (L : Family) (a : I → ℝ) (z m : ℝ)
    (h : ∑ i, a i = Fintype.card I * m) :
    ∑ i, L.loss (a i) z = Fintype.card I * L.loss m z := by
  simp only [Family.loss,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,h]
  ring

variable {F : C.Fit}

theorem fitsMeans (hn : ∀ k, 0 < n k) :
    F.Minimizes L n y ↔ ∀ k, L.mean (F.index k) = y k := by
  classical
  constructor
  · intro h k
    apply (L.cellMinimum _ _).mp
    intro w
    let z := Function.update F.index k w
    have e := h (C.encode z)
    rw [saturated,objective,objective,← sum_erase_add _ _ (mem_univ k),
      ← sum_erase_add _ (fun j => n j * L.loss (y j) (z j)) (mem_univ k)] at e
    have s : ∑ j ∈ univ.erase k, n j * L.loss (y j) (z j) =
        ∑ j ∈ univ.erase k, n j * L.loss (y j) (F.index j) := by
      apply sum_congr rfl
      intro j hj
      simp [z,Function.update_of_ne (mem_erase.mp hj).1]
    rw [s,add_le_add_iff_left,mul_le_mul_iff_right₀ (hn k)] at e
    simpa [z] using e
  intro h Z
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    ((L.cellMinimum _ _).mpr (h k) (Z.index k)) (hn k).le

theorem uniqueIndex (hn : ∀ k, 0 < n k) (h : F.Minimizes L n y)
    {Z : C.Fit} (hz : Z.Minimizes L n y) : F.index = Z.index := by
  ext k
  exact L.inc.injective (((fitsMeans hn).mp h k).trans ((fitsMeans hn).mp hz k).symm)

theorem finiteFit (C : Reference G T) (L : Family) (hn : ∀ k, 0 < n k)
    (y : G × T → ℝ) :
    (∃ F : C.Fit, F.Minimizes L n y) ↔ ∀ k, ∃ z, L.mean z = y k := by
  constructor
  · rintro ⟨F,h⟩ k
    exact ⟨_,(fitsMeans hn).mp h k⟩
  intro h
  choose z hz using h
  exact ⟨C.encode z,(fitsMeans hn).mpr (by rw [saturated]; exact hz)⟩

theorem finiteCount (C : Reference G T) (hn : ∀ k, 0 < n k) (y : G × T → ℝ) :
    (∃ F : C.Fit, F.Minimizes poisson n y) ↔ ∀ k, 0 < y k := by
  rw [finiteFit _ _ hn]
  exact forall_congr' fun k => ⟨by rintro ⟨z,h⟩; rw [← h]; exact exp_pos z,
    fun h => ⟨log (y k),exp_log h⟩⟩

theorem finiteBinary (C : Reference G T) (hn : ∀ k, 0 < n k) (y : G × T → ℝ) :
    (∃ F : C.Fit, F.Minimizes bernoulli n y) ↔ ∀ k, 0 < y k ∧ y k < 1 := by
  rw [finiteFit _ _ hn]
  exact forall_congr' fun k => ⟨by rintro ⟨z,h⟩; rw [← h]; exact logisticRange z,
    fun h => ⟨_,logisticLogit h.1 h.2⟩⟩

end Reference

end
end CausalEconometrics.NonlinearDID
