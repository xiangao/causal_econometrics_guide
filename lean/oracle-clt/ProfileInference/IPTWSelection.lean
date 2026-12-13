import ProfileInference.IPTWCap
import ProfileInference.GFormulaLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

/-- Orient both independent shocks toward the specified treatment.
For always use (X,V) and intercepts (-.5,.3). For never use (-X,-V)
and intercepts (.5,.5). -/
def prob (a b x v : ℝ) :=
  sigmoid (a+4*x/5) * sigmoid (b+4*(x/2+v)/5)

theorem probPos (a b x v : ℝ) : 0 < prob a b x v :=
  mul_pos (sigmoid_pos _) (sigmoid_pos _)

theorem baseline (a b v : ℝ) : StrictMono (fun x => prob a b x v) := by
  intro x y h
  exact mul_lt_mul (sigmoid_strictMono (by linarith : a+4*x/5 < a+4*y/5))
    (sigmoid_monotone (by linarith)) (sigmoid_pos _) (sigmoid_pos _).le

theorem innovation (a b x : ℝ) : StrictMono (prob a b x) :=
  fun u v h => mul_lt_mul_of_pos_left (sigmoid_strictMono (by linarith)) (sigmoid_pos _)

variable (a b q c : ℝ)

def r (x v : ℝ) := keep q c (prob a b x v)

def centered (z : ℝ × ℝ) :=
  let f := r a b q c
  3/4*z.1*(f z.1 z.2-f 0 z.2) + 1/2*z.2*(f z.1 z.2-f z.1 0)

theorem direction (f : ℝ → ℝ) (hf : Monotone f) (x : ℝ) : 0 ≤ x*(f x-f 0) := by
  rcases le_total x 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hf h))
  exact mul_nonneg h (sub_nonneg.mpr (hf h))

variable (hq : 0 < q) (hc : 0 < c)
include hq hc

theorem signed (z : ℝ × ℝ) : 0 ≤ centered a b q c z := by
  have k := monotone hq hc
  have u := direction (fun x => r a b q c x z.2) (k.comp (baseline a b z.2).monotone) z.1
  have v := direction (r a b q c z.1) (k.comp (innovation a b z.1).monotone) z.2
  unfold centered
  dsimp
  linarith

theorem active : ∃ z, 0 < centered a b q c z := by
  obtain ⟨t,e⟩ := ((tendsto_sigmoid_atBot.eventually
    (gt_mem_nhds (div_pos hq hc))).and (eventually_lt_atBot a)).exists
  let x := (t-a)*5/4
  have hx : x < 0 := by unfold x; linarith [e.2]
  have l : prob a b x 0 < q/c := by
    apply lt_trans (mul_lt_of_lt_one_right (sigmoid_pos _) (sigmoid_lt_one _))
    rw [show a+4*x/5 = t by unfold x; ring]
    exact e.1
  have k := strict hq hc (baseline a b 0 hx) (by simpa [mul_comm] using (lt_div_iff₀ hc).mp l)
  refine ⟨(x,0),?_⟩
  simp only [centered,mul_zero,zero_mul,add_zero]
  exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr k)

end
end CausalEconometrics.IPTW
