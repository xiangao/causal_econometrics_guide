import ProfileInference.CoxTimeline

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Timeline
variable {J : Type} {n i j k : ℕ} {z : Path J} {t : ℝ}
variable [Fintype J] {b d : J → ℝ}

def weight (b : J → ℝ) (z : Path J) (t : ℝ) (i : ℕ) :=
  if t ≤ (z i).2.1 then exp (lin (z i).1 b) else 0

def point (d : J → ℝ) (z : Path J) (i : ℕ) := lin (z i).1 d

def diff (n : ℕ) (b d : J → ℝ) (z : Path J) (t : ℝ) (i : ℕ) :=
  point d z i - center n (weight b z t) (point d z)

def term (n : ℕ) (b d : J → ℝ) (z : Path J) (i : ℕ) :=
  if (z i).2.2 then diff n b d z (z i).2.1 i / Real.sqrt n else 0

def slot (n : ℕ) (b d : J → ℝ) (z : Path J) (k : ℕ) :=
  ∑ i ∈ range n, if pos n z i = k then term n b d z i else 0

abbrev Past (J : Type) := (ℕ → J → ℝ) × (ℕ → ℝ)
def past (n : ℕ) (b d : J → ℝ) (k : ℕ) (z : Path J) : Past J :=
  (fun i => (z i).1, fun l => if l < k then slot n b d z l else 0)

theorem selected (b d : J → ℝ) (p : i < n) (e : pos n z i = k) :
    slot n b d z k = term n b d z i := by
  rw [slot,sum_eq_single_of_mem i (mem_range.mpr p),ite_eq_left e]
  intro j hj a
  exact ite_eq_right fun q => a (uniquePos (mem_range.mp hj) p (q.trans e.symm))

omit [Fintype J] in
theorem profile (z : Path J) (t : ℝ) (j : ℕ) : (cut z t j).1 = (z j).1 := by
  unfold cut;split <;> rfl

theorem atRisk (z : Path J) {s t : ℝ} (q : s ≤ t) (b : J → ℝ) :
    weight b (cut z t) s = weight b z s := by
  funext j
  simp only [weight,profile]
  by_cases a : (z j).2.1 < t
  · simp [cut,a]
  simp [cut,a,q,q.trans (le_of_not_gt a)]

theorem unchanged (z : Path J) {s t : ℝ} (q : s ≤ t) (b d : J → ℝ) (i : ℕ) :
    diff n b d (cut z t) s i = diff n b d z s i := by
  have e : point d (cut z t) = point d z := funext fun j => by simp [point,profile]
  rw [diff,diff,atRisk z q b,e]

omit [Fintype J] in
theorem oldPos (a : (z j).2.1 < t) : pos n (cut z t) j = pos n z j := by
  unfold pos
  congr 1
  apply filter_congr
  intro l _
  have e : cut z t j = z j := ite_eq_left a
  simp only [earlier,e]
  by_cases p : (z l).2.1 < t
  · simp [cut,p]
  have u := a.trans_le (le_of_not_gt p)
  simp [cut,p,not_lt.mpr a.le,a.ne',not_lt.mpr u.le,u.ne']

theorem known (z : Path J) (b d : J → ℝ) (n : ℕ) (t : ℝ) :
    past n b d (count n z t) (cut z t) = past n b d (count n z t) z := by
  refine Prod.ext (funext (profile z t)) (funext fun l => ?_)
  simp only [past]
  split
  case isFalse => rfl
  rename_i h
  apply sum_congr rfl
  intro j _
  by_cases p : (z j).2.1 < t
  · have e : cut z t j = z j := ite_eq_left p
    simp only [oldPos p,e,term,unchanged z p.le]
  have u : count n z t ≤ pos n z j := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,Or.inl
      (((mem_filter.mp hi).2).trans_le (le_of_not_gt p))⟩
  simp [term,cut,p,(h.trans_le u).ne']

end Timeline

end
end CausalEconometrics.Cox
