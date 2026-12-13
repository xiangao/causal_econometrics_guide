import ProfileInference.KMMix
import ProfileInference.KMArea
import ProfileInference.GFormulaLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

/-- x is standardized age and b indicates sex. At cap one the
retained mass equals the assignment probability (the crude arm). -/
def value (b : Bool) : ℝ := if b then 1 else 0
def treat (x : ℝ) (b : Bool) := sigmoid (-1+3*x/10+2*value b/5)
def retention (a : Bool) (c x : ℝ) (b : Bool) :=
  min 1 (c*(if a then treat x b else 1-treat x b))

def response (a : Bool) (t x : ℝ) (b : Bool) :=
  surv (11/100) (7/5) (-2*value a/5+3*x/10+3*value b/10) t

theorem cappedMass {p : ℝ} (hp : 0 < p) (c : ℝ) :
    p * min (1/p) c = min 1 (c*p) := by
  rw [mul_min_of_nonneg _ _ hp.le,mul_div_cancel₀ _ hp.ne',mul_comm]

theorem crude (a : Bool) (x : ℝ) (b : Bool) :
    retention a 1 x b = (if a then treat x b else 1-treat x b) := by
  rw [retention,one_mul,min_eq_right]
  split
  · exact (sigmoid_lt_one _).le
  exact sub_le_self _ (sigmoid_pos _).le

theorem direction {c : ℝ} (p : 0 < c) :
    Increasing (retention true c) ∧ Decreasing (retention false c) := by
  have a : Increasing treat := by
    constructor
    · intro b x y h
      exact sigmoid_monotone (by linarith)
    intro x
    exact sigmoid_monotone (by norm_num [value])
  have t {u v : ℝ} (h : u ≤ v) : min 1 (c*u) ≤ min 1 (c*v) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left h p.le)
  exact ⟨⟨fun b _ _ h => t (a.1 b h),fun x => t (a.2 x)⟩,
    ⟨fun b _ _ h => t (sub_le_sub_left (a.1 b h) 1),fun x => t (sub_le_sub_left (a.2 x) 1)⟩⟩

theorem retentionRange {c : ℝ} (a : Bool) (p : 0 < c) : UnitRange (retention a c) := by
  intro x b
  refine ⟨lt_min one_pos (mul_pos p ?_),min_le_left _ _⟩
  split
  · exact sigmoid_pos _
  exact sub_pos.mpr (sigmoid_lt_one _)

theorem survivalOrder (a : Bool) {t : ℝ} (h : 0 ≤ t) :
    Decreasing (response a t) ∧ UnitRange (response a t) := by
  have m := antitoneIndex (7/5) (by norm_num : (0:ℝ) ≤ 11/100) h
  refine ⟨⟨?_,?_⟩,fun x b => survBounds _ _ _ _ (by norm_num) h⟩
  · intro b x y l
    apply m; linarith
  intro x
  apply m; norm_num [value]

def contrast (P : Measure ℝ) (c t : ℝ) :=
  meanUnder P (retention true c) (response true t) -
  meanUnder P (retention false c) (response false t)

def gain (P : Measure ℝ) (t : ℝ) := avg P (response true t) - avg P (response false t)

theorem attenuated (P : Measure ℝ) [IsProbabilityMeasure P] {c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) : contrast P c t ≤ gain P t := by
  have i := survivalOrder true ht
  have j := survivalOrder false ht
  exact sub_le_sub (lower P (direction hc).1 i.1 (retentionRange _ hc) i.2)
    (higher P (direction hc).2 j.1 (retentionRange _ hc) j.2)

end
end CausalEconometrics.KM
