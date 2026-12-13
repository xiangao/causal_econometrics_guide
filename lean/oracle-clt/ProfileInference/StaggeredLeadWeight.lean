import ProfileInference.StaggeredLeadDesign
import ProfileInference.StaggeredLeadProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
open Classical Projection
variable {I T G J : Type} [Fintype I] (D : Schedule I T G J)

def units (c : Option G) := univ.filter fun i => D.group i = c
def count (c : Option G) : ℝ := (D.units c).card

def Covered := ∀ c, 0 < D.count c

theorem member {i : I} {c : Option G} : i ∈ D.units c ↔ D.group i = c := by simp [units]

theorem inhabitedGroup (h : D.Covered) (c : Option G) : ∃ i, D.group i = c := by
  have hp : 0 < (D.units c).card := by exact_mod_cast (show 0 < ((D.units c).card : ℝ) from h c)
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i,D.member.mp hi⟩

def share (k c : Option G) := if c = k then (D.count k)⁻¹ else 0

def signedShare (g : G) (c : Option G) := D.share (some g) c - D.share none c

def weightAt (g : G) (s : T) (c : Option G) (t : T) :=
  (if t = s then D.signedShare g c else 0) -
  (if t = D.base g then D.signedShare g c else 0)

def weights (g : G) (s : T) (it : I × T) := D.weightAt g s (D.group it.1) it.2

def change (c : Option G) (s b : T) (y : I × T → ℝ) :=
  (∑ i ∈ D.units c, (y (i,s) - y (i,b))) / D.count c

def did (g : G) (s : T) (y : I × T → ℝ) :=
  D.change (some g) s (D.base g) y - D.change none s (D.base g) y

theorem groupChange (c : Option G) (s b : T) (y : I × T → ℝ) :
    (∑ i, D.share c (D.group i) * (y (i,s) - y (i,b))) = D.change c s b y := by
  simp only [share, ite_mul, zero_mul, ← sum_filter, ← mul_sum, change, units, div_eq_inv_mul]

theorem constantChange (h : D.Covered) (c : Option G) (s b : T) (y : I × T → ℝ)
    (z : ℝ) (hz : ∀ i, D.group i = c → y (i,s) - y (i,b) = z) : D.change c s b y = z := by
  unfold change
  rw [sum_congr rfl (fun i hi => hz i (D.member.mp hi)), sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ z (h c).ne'

variable [Fintype T]

theorem unitPair (g : G) (s : T) (y : I × T → ℝ) (i : I) :
    (∑ t, D.weights g s (i,t) * y (i,t)) =
      D.signedShare g (D.group i) * (y (i,s) - y (i,D.base g)) := by
  simp [weights,weightAt,sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem weighted (g : G) (s : T) (y : I × T → ℝ) :
    pair (D.weights g s) y = D.did g s y := by
  rw [pair, Fintype.sum_prod_type]
  simp_rw [D.unitPair, signedShare, sub_mul, sum_sub_distrib, D.groupChange]
  rfl

variable [Fintype J] {g : G} {s : T}

omit [Fintype T] in
theorem readLead (h : D.Covered) (hs : D.Lead g s) (all : Bool) (p : Coeff I T G J) :
    D.did g s (D.reg all p) = p.2.2.1 g s := by
  unfold did
  rw [D.constantChange h (some g) _ _ _ (p.2.1 s - p.2.1 (D.base g) + p.2.2.1 g s)
        (fun i hi => by rw [D.before all p hi hs,D.reference all p hi]; ring),
      D.constantChange h none _ _ _ (p.2.1 s - p.2.1 (D.base g))
        (fun i hi => by rw [D.never all p hi,D.never all p hi]; ring)]
  ring

theorem leadUnique (h : D.Covered) (hs : D.Lead g s) (all : Bool)
    (p : Coeff I T G J) (y : I × T → ℝ) (hp : Best (D.reg all) y p) :
    D.estimate all g s y = p.2.2.1 g s := by
  rw [← D.readLead h hs all p, ← fitted hp, D.readLead h hs]
  rfl

theorem fittedLead (h : D.Covered) (hs : D.Lead g s) (all : Bool) (y : I × T → ℝ) :
    D.estimate all g s y = pair (D.weights g s) (proj (D.reg all) y) := by
  rw [D.weighted, proj, D.readLead h hs]
  rfl

theorem residualGap (h : D.Covered) (hs : D.Lead g s) (all : Bool) (y : I × T → ℝ) :
    D.estimate all g s y - D.did g s y = -D.did g s (y - proj (D.reg all) y) := by
  rw [D.fittedLead h hs, ← D.weighted, ← D.weighted, subtract]
  ring

end Schedule

end
end CausalEconometrics.Staggered
