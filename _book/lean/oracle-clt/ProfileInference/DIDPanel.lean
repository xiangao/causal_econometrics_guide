import ProfileInference.DIDObjective

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

variable {I : Type}

def Affine (x f : I → ℝ) := ∃ a b : ℝ, ∀ i, f i = a + b * x i

def Within (g : I → ℕ) (x f : I → ℝ) :=
  ∀ c, ∃ a b : ℝ, ∀ i, g i = c → f i = a + b * x i

theorem Affine.within {x f : I → ℝ} (h : Affine x f) (g : I → ℕ) : Within g x f := by
  obtain ⟨a,b,h⟩ := h
  exact fun _ => ⟨a,b,fun i _ => h i⟩

theorem Affine.addScale {x f z : I → ℝ} (h : Affine x f) (k : Affine x z) (r : ℝ) :
    Affine x (f + r • z) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  exact ⟨a+r*c,b+r*d,fun i => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,k]; ring⟩

theorem Within.addScale {g : I → ℕ} {x f z : I → ℝ} (h : Within g x f) (k : Within g x z)
    (r : ℝ) : Within g x (f + r • z) := by
  intro t
  obtain ⟨a,b,h⟩ := h t
  obtain ⟨c,d,k⟩ := k t
  exact ⟨a+r*c,b+r*d,fun i e => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h i e,k i e]; ring⟩

theorem affineZero (x : I → ℝ) : Affine x 0 := ⟨0,0,by simp⟩

/-- A reference cell has no free cohort-by-date adjustment.
Dates start at zero. The never-treated cohort is coded N. -/
structure Design (I : Type) where
  N : ℕ
  g : I → ℕ
  x : I → ℝ
  ref : ℕ → ℕ → Bool
  individual : Bool

namespace Design
variable (D : Design I)

structure Fit where
  a : I → ℝ
  b : Panel I
  d : Panel I
  intercept : D.individual = false → Within D.g D.x a
  time : ∀ t, Affine D.x (b t)
  cell : ∀ t, Within D.g D.x (d t)
  zero : ∀ t i, D.ref (D.g i) t = true → d t i = 0

variable {D}
def Fit.pred (F : D.Fit) : Panel I := fun t i => F.a i + F.b t i + F.d t i

def Fit.along (F L : D.Fit) (r : ℝ) : D.Fit where
  a := F.a + r • L.a
  b := F.b + r • L.b
  d := F.d + r • L.d
  intercept h := (F.intercept h).addScale (L.intercept h) r
  time t := (F.time t).addScale (L.time t) r
  cell t := (F.cell t).addScale (L.cell t) r
  zero t i h := by simp [F.zero t i h,L.zero t i h]

theorem Fit.predAlong (F L : D.Fit) (r : ℝ) :
    (F.along L r).pred = F.pred + r • L.pred := by
  ext t i
  simp only [pred,along,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [Fintype I]

def Fit.Optimal (F : D.Fit) (y : Panel I) :=
  ∀ Z : D.Fit, loss D.N y F.pred ≤ loss D.N y Z.pred

theorem Fit.normal {F : D.Fit} {y : Panel I} (h : F.Optimal y) (L : D.Fit) :
    pair D.N L.pred (y-F.pred) = 0 := by
  apply score
  intro a
  rw [← F.predAlong]
  exact h _

theorem Fit.optimalIff (F : D.Fit) (y : Panel I) :
    F.Optimal y ↔ ∀ L : D.Fit, pair D.N L.pred (y-F.pred) = 0 := by
  refine ⟨fun h => Fit.normal h,?_⟩
  intro h Z
  have e := h (Z.along F (-1))
  rw [Fit.predAlong,neg_one_smul,← sub_eq_add_neg] at e
  have k := lossDifference D.N y F.pred _ e
  rw [add_sub_cancel] at k
  exact sub_nonneg.mp (k.symm ▸ sum_nonneg (fun t _ => sum_nonneg (fun i _ => sq_nonneg _)))

end Design

end
end CausalEconometrics.ETWFE
