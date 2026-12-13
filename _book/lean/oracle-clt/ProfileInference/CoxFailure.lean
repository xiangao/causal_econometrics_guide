import ProfileInference.CoxWeibull

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

/-- Conditional on remaining at risk just before t, exactly person i
fails and all others survive the short interval. The censoring draw
is independent given profiles and we condition on no intervening withdrawals. -/
def single (n : ℕ) (S : ℕ → ℝ → ℝ) (t : ℝ) (i : ℕ) (u : ℝ) :=
  (1-S i (t+u)/S i t) * ∏ j ∈ (range n).erase i, S j (t+u)/S j t

theorem oneRate (n : ℕ) (S : ℕ → ℝ → ℝ) (t : ℝ) (v : ℕ → ℝ)
    (p : ∀ i, 0 < S i t)
    (h : ∀ i, HasDerivAt (S i) (-v i*S i t) t) (i : ℕ) :
    Tendsto (fun u => single n S t i u/u) (𝓝[>] 0) (𝓝 (v i)) := by
  have a : Tendsto (fun u => (1-S i (t+u)/S i t)/u) (𝓝[>] 0) (𝓝 (v i)) := by
    have k := ((h i).tendsto_slope_zero_right.neg.div_const (S i t))
    rw [neg_mul,neg_neg,mul_div_cancel_right₀ _ (p i).ne'] at k
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have e : 0 < u := hu
    rw [smul_eq_mul]
    field_simp [(p i).ne']
    ring
  have b (j) : Tendsto (fun u => S j (t+u)/S j t) (𝓝[>] 0) (𝓝 1) := by
    have k : Tendsto (fun u => t+u) (𝓝[>] 0) (𝓝 t) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_add t
    simpa [(p j).ne'] using (((h j).continuousAt.tendsto.comp k).div_const (S j t))
  have k := a.mul (tendsto_finsetProd ((range n).erase i) (fun j _ => b j))
  simpa [single,mul_div_right_comm] using k

theorem partialLaw {n i : ℕ} (hi : i < n) (S : ℕ → ℝ → ℝ) (t k : ℝ) (v : ℕ → ℝ)
    (p : ∀ j, 0 < S j t) (q : 0 < k)
    (h : ∀ j, HasDerivAt (S j) (-(k*exp (v j))*S j t) t) :
    Tendsto (fun u => single n S t i u / ∑ j ∈ range n, single n S t j u)
      (𝓝[>] 0) (𝓝 (exp (v i) / ∑ j ∈ range n, exp (v j))) := by
  have l := oneRate n S t (fun j => k*exp (v j)) p h
  have a : 0 < ∑ j ∈ range n, k*exp (v j) :=
    sum_pos (fun _ _ => mul_pos q (exp_pos _)) ⟨i,mem_range.mpr hi⟩
  rw [← conditional n v k q]
  apply ((l i).div (tendsto_finsetSum (range n) (fun j _ => l j)) a.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have e : 0 < u := hu
  rw [Pi.div_apply,← sum_div,div_div_div_cancel_right₀ e.ne']

end
end CausalEconometrics.Cox
