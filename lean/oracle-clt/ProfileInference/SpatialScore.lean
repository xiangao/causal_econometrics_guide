import ProfileInference.SpatialIdentify

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

/-- The first probability is conditional on inclusion in the risk
set. The exposure probabilities are conditional on the arm. -/
structure Fit where
  cohort : ℝ
  exposure : Bool → ℝ
  pred : Bool → ℝ

def Fit.q (F : Fit) (w : Bool) :=
  (if w then F.cohort else 1-F.cohort) * F.exposure w

def Fit.Valid (F : Fit) := ∀ w, 0 < F.q w

namespace Cell
variable {I : Type} {D : Cell I}

def flag (D : Cell I) (w : Bool) (i : I) : ℝ :=
  if D.W i = w ∧ D.atG i = true then 1 else 0

def adjusted (D : Cell I) (w : Bool) (q f : I → ℝ) (i : I) :=
  f i + D.flag w i / q i * (D.change i - f i)

def signal (D : Cell I) (F : Fit) : I → ℝ :=
  D.adjusted true (fun _ => F.q true) (fun _ => F.pred true) -
  D.adjusted false (fun _ => F.q false) (fun _ => F.pred false)

theorem weightFlag (D : Cell I) (p : I → ℝ) (w : Bool) (i : I) :
    p i * D.flag w i = D.joint p w i := by
  unfold flag joint arm part
  split_ifs <;> simp_all

variable [Fintype I] {p : I → ℝ} {F : Fit}

theorem armMoment (D : Cell I) (p : I → ℝ) (w : Bool) (q f : ℝ) :
    moment p (D.adjusted w (fun _ => q) (fun _ => f)) =
      total p * f + (moment (D.joint p w) D.change - total (D.joint p w) * f) / q := by
  simp only [moment,adjusted,total,sum_mul,sum_div,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← weightFlag]
  ring

def error (D : Cell I) (p : I → ℝ) (F : Fit) (w : Bool) :=
  (D.chance p w - F.q w) / F.q w * (D.regression p w - F.pred w)

theorem armBias (o : D.Overlap p) (v : F.Valid) (w : Bool) :
    avg p (D.adjusted w (fun _ => F.q w) (fun _ => F.pred w)) =
      D.regression p w + D.error p F w := by
  rw [avg,armMoment,error,chance,regression,← recover (o.positive w).ne' D.change]
  field_simp [(v w).ne',o.mass.ne']
  ring

theorem scoreGap {U : Potential I} (h : D.Consistent U) (o : D.Overlap p) (v : F.Valid) :
    avg p (D.signal F) - D.effect p U =
      (avg (D.joint p true) (U.untreated - U.base) -
       avg (D.joint p false) (U.untreated - U.base)) +
      (D.error p F true - D.error p F false) := by
  rw [signal,avgDifference,armBias o v,armBias o v,← directGap h]
  ring

def Correct (D : Cell I) (p : I → ℝ) (F : Fit) :=
  ∀ w, F.q w = D.chance p w ∨ F.pred w = D.regression p w

theorem nuisances (o : D.Overlap p) (F : Fit)
    (h : (F.cohort = D.cohort p ∧ F.exposure = D.exposure p) ∨
      F.pred = D.regression p) : D.Correct p F := by
  intro w
  rcases h with h | h
  · exact Or.inl (by rw [Fit.q,h.1,h.2,factor o])
  exact Or.inr (congrFun h w)

theorem dr {K : Type} [Fintype K] [DecidableEq K] {later : I → K}
    {U : Potential I} (h : D.Consistent U) (o : D.Overlap p)
    (pt : D.Parallel p U later) (v : F.Valid) (ok : D.Correct p F) :
    avg p (D.signal F) = D.effect p U := by
  have e (w : Bool) : D.error p F w = 0 := by
    rcases ok w with a|a <;> simp [error,a]
  rw [signal,avgDifference,armBias o v,armBias o v,e,e,add_zero,add_zero]
  exact notYetIdentifies h o pt

end Cell

end
end CausalEconometrics.Spatial
