import ProfileInference.CoxDensity
import ProfileInference.CoxExit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Timeline
variable {J : Type} {n i j k : ℕ} {z : Path J} {t : ℝ}
variable [Fintype J] {b d : J → ℝ}

def test (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (z : Path J) (t : ℝ) :=
  if count n z t = k then f (past n b d k z) else 0

def payment (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (z : Path J) (t : ℝ) (i : ℕ) :=
  test n b d k f z t * (diff n b d z t i / Real.sqrt n)

theorem visible (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (z : Path J) (t : ℝ) (i : ℕ) :
    payment n b d k f (cut z t) t i = payment n b d k f z t i := by
  have h : count n (cut z t) t = count n z t := by
    unfold count
    congr 1
    apply filter_congr
    intro j _
    unfold cut
    split <;> simp_all
  rw [payment,payment,unchanged z le_rfl,test,test,h]
  by_cases e : count n z t = k
  · subst k; rw [known]
  simp [e]

variable {W : Type} [MeasurableSpace W] {u : W → Path J} {s : W → ℝ}
  (m : Measurable u) (a : Measurable s)
include m

omit [Fintype J] in
theorem timeMeas (i : ℕ) : Measurable (fun w => (u w i).2.1) :=
  ((measurable_pi_apply i).comp m).snd.fst

omit [Fintype J] in
theorem statusMeas (i : ℕ) : MeasurableSet {w | (u w i).2.2 = true} :=
  ((measurable_pi_apply i).comp m).snd.snd (measurableSet_singleton true)

omit [Fintype J] in
theorem posMeas (n i : ℕ) : Measurable (fun w => pos n (u w) i) := by
  simp only [pos,card_filter]
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite _ measurable_const measurable_const
  have h : MeasurableSet {w : W | j < i} := by simp
  exact (measurableSet_lt (timeMeas m j) (timeMeas m i)).union
    ((measurableSet_eq_fun (timeMeas m j) (timeMeas m i)).inter h)

theorem pointMeas (d : J → ℝ) (i : ℕ) : Measurable (fun w => point d (u w) i) :=
  (Design.measurableLin d).comp ((measurable_pi_apply i).comp m).fst

include a in
theorem weightMeas (b : J → ℝ) (i : ℕ) : Measurable (fun w => weight b (u w) (s w) i) :=
  Measurable.ite (measurableSet_le a (timeMeas m i)) (pointMeas m b i).exp measurable_const

include a in
theorem diffMeas (n : ℕ) (b d : J → ℝ) (i : ℕ) :
    Measurable (fun w => diff n b d (u w) (s w) i) :=
  (pointMeas m d i).sub ((Finset.measurable_sum (range n) (fun j _ =>
    (weightMeas m a b j).mul (pointMeas m d j))).div
    (Finset.measurable_sum (range n) fun j _ => weightMeas m a b j))

theorem slotMeas (n : ℕ) (b d : J → ℝ) (k : ℕ) :
    Measurable (fun w => slot n b d (u w) k) := by
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (posMeas m n i (measurableSet_singleton k))
    (Measurable.ite (statusMeas m i)
      ((diffMeas m (timeMeas m i) n b d i).div_const _) measurable_const) measurable_const

theorem pastMeas (n : ℕ) (b d : J → ℝ) (k : ℕ) :
    Measurable (fun w => past n b d k (u w)) := by
  refine Measurable.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp m).fst) (Measurable.of_eval fun j => ?_)
  by_cases l : j < k
  · simpa [l] using slotMeas m n b d j
  simp only [l,↓reduceIte]
  exact measurable_const

include a in
theorem paymentMeas (n : ℕ) (b d : J → ℝ) (k i : ℕ) {f : Past J → ℝ} (mf : Measurable f) :
    Measurable (fun w => payment n b d k f (u w) (s w) i) := by
  have e : Measurable (fun w => count n (u w) (s w)) := by
    simp only [count,card_filter]
    apply Finset.measurable_sum
    exact fun j _ => Measurable.ite (measurableSet_lt (timeMeas m j) a)
      measurable_const measurable_const
  exact (Measurable.ite (e (measurableSet_singleton k))
    (mf.comp (pastMeas m n b d k)) measurable_const).mul ((diffMeas m a n b d i).div_const _)

end Timeline

end
end CausalEconometrics.Cox
