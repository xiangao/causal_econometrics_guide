import ProfileInference.RichIVTrees

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

/-- An atomless covariate on which the target is strictly increasing
cannot be fitted consistently by a sequence of fixed-size forests. -/
theorem forestLimit {μ : Measure ℝ} [NullSingletonClass μ] {I : Set ℝ}
    (mass : 0 < μ I) {p : ℝ → ℝ} (inc : StrictMonoOn p I)
    {k d : ℕ} (F : ℕ → Forest k d) :
    ¬ TendstoInMeasure μ (fun n => (F n).predict) atTop p := by
  intro h
  obtain ⟨s,_,ae⟩ := h.exists_seq_tendsto_ae
  let good := {x | Tendsto (fun i => (F (s i)).predict x) atTop (𝓝 (p x))}
  have inf : (I ∩ good).Infinite := by
    intro fin
    have e : I ∩ good =ᵐ[μ] I := by
      filter_upwards [ae] with x hx
      exact ⟨fun a => a.1,fun a => ⟨a,hx⟩⟩
    exact mass.ne' ((measure_congr e).symm.trans (fin.measure_zero μ))
  obtain ⟨T,ht,ct⟩ := inf.exists_subset_card_eq (k*(2^d-1)+2)
  have lim (i : T) : Tendsto (fun n => (F (s n)).predict i) atTop (𝓝 (p i)) :=
    (ht i.property).2
  have sep : ∀ᶠ n in atTop, ∀ i j : T, i ≠ j →
      (F (s n)).predict i ≠ (F (s n)).predict j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · simp [e]
    have ne : p i ≠ p j := fun h => e (Subtype.ext
      (inc.injOn (ht i.property).1 (ht j.property).1 h))
    filter_upwards [((lim i).sub (lim j)).eventually_ne (sub_ne_zero.mpr ne)] with n hn
    exact fun _ => sub_ne_zero.mp hn
  obtain ⟨n,hsep⟩ := sep.exists
  have inj : Function.Injective (fun i : T => (F (s n)).index i) := by
    intro i j e
    by_contra ne
    exact hsep i j ne ((F (s n)).cells (congrArg Fin.val e))
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,ct,Fintype.card_fin] at size
  omega

def logitIndex (x : ℝ) := 0.3 + x + 2*Real.sin (2.5*Real.pi*x)
def bookP (x : ℝ) := 1/(1+Real.exp (-logitIndex x))

theorem rising : StrictMonoOn bookP (Set.Icc 0 (1/5)) := by
  have arg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/5)) :
      2.5*Real.pi*t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have l := mul_nonneg Real.pi_pos.le ht.1
    have r := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
    constructor <;> linarith [Real.pi_pos]
  intro x hx y hy h
  have sin := Real.strictMonoOn_sin (arg hx) (arg hy)
    (mul_lt_mul_of_pos_left h (by positivity))
  have g : logitIndex x < logitIndex y := by unfold logitIndex; linarith
  unfold bookP
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg g)) _)

theorem fixedLearner {μ : Measure ℝ} [NullSingletonClass μ]
    (mass : 0 < μ (Set.Icc 0 (1/5))) (F : ℕ → Forest 500 5) :
    ¬ TendstoInMeasure μ (fun n => (F n).predict) atTop bookP :=
  forestLimit mass rising F

end
end CausalEconometrics.RichIV
