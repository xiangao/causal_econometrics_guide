import ProfileInference.TableVariance

/-! Chapter 8, att-normalization. The numerator uses the same normalization
for treated and untreated residuals. Allow arbitrary dependence of the fits. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def centered (A S : ℕ → Ω → ℝ) (θ : ℝ) (i : ℕ) (ω : Ω) :=
  S i ω - A i ω * θ

def share (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := scoreMean n (fun i => A i ω)

def estimate (A : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  scoreMean n (fun i => F n i ω) / share A n ω

def residual (A : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :=
  F n i ω - A i ω * estimate A F n ω

def influence (A : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :=
  residual A F n i ω / share A n ω

structure Study (P : Measure Ω) (A S : ℕ → Ω → ℝ) (θ t : ℝ) : Prop where
  ma : ∀ i, Measurable (A i)
  ms : ∀ i, Measurable (S i)
  binary : ∀ i ω, A i ω = 0 ∨ A i ω = 1
  treatment : Pairwise (fun i j => IndepFun (A i) (A j) P)
  same : ∀ i, IdentDistrib (A i) (A 0) P P
  fraction : ∫ ω, A 0 ω ∂P = t
  pos : 0 < t
  moment : MemLp (centered A S θ 0) 2 P
  indep : iIndepFun (centered A S θ) P
  ident : ∀ i, IdentDistrib (centered A S θ i) (centered A S θ 0) P P
  center : ∫ ω, centered A S θ 0 ω ∂P = 0

def smallMean (P : Measure Ω) (S : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) :=
  TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
    scoreMean n (fun i => F n i ω - S i ω)) atTop 0

def smallSquare (P : Measure Ω) (S : ℕ → Ω → ℝ) (F : ℕ → ℕ → Ω → ℝ) :=
  TendstoInMeasure P (fun n ω =>
    scoreMean n (fun i => (F n i ω - S i ω)^2)) atTop 0

variable {A S : ℕ → Ω → ℝ} {θ t : ℝ} {F : ℕ → ℕ → Ω → ℝ}

theorem Study.shareLimit (h : Study P A S θ t) :
    ∀ᵐ ω ∂P, Tendsto (fun n => share A n ω) atTop (𝓝 t) := by
  have int : Integrable (A 0) P := (integrable_const (1 : ℝ)).mono'
    (h.ma 0).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rcases h.binary 0 ω with b|b <;> simp [b])
  rw [← h.fraction]
  exact strong_law_ae_real A int h.treatment h.same

theorem Study.estimateLimit (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) :
    TendstoInMeasure P (estimate A F) atTop (fun _ => θ) := by
  have ma := h.ma
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable; unfold estimate share scoreMean; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (TendstoInMeasure.comp rate mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub,inc,?_⟩
  have avg := strong_law_ae_real _ (h.moment.integrable (by norm_num))
    (fun _ _ hij => h.indep.indepFun hij) h.ident
  rw [h.center] at avg
  filter_upwards [ae,avg,h.shareLimit] with ω he hx ha
  let k := ns ∘ sub
  have hk : Tendsto k atTop atTop := mono.tendsto_atTop.comp inc.tendsto_atTop
  have hs : Tendsto (fun j => Real.sqrt (k j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  change Tendsto (fun j => Real.sqrt (k j) *
    scoreMean (k j) (fun i => F (k j) i ω - S i ω)) atTop (𝓝 0) at he
  have lim := (((he.mul hs.inv_tendsto_atTop).add (hx.comp hk)).div (ha.comp hk) h.pos.ne').add
    (tendsto_const_nhds (x := θ))
  simp only [zero_mul,zero_add,zero_div] at lim
  apply lim.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    (ha.comp hk).eventually (lt_mem_nhds h.pos)] with j hj hj'
  change 0 < share A (ns (sub j)) ω at hj'
  simp only [Pi.div_apply,Pi.inv_apply,Function.comp_apply,estimate,k]
  rw [← eq_sub_iff_add_eq, div_eq_iff hj'.ne', sub_mul,div_mul_cancel₀ _ hj'.ne']
  rw [mul_comm (Real.sqrt _),mul_inv_cancel_right₀ (show 0 < Real.sqrt (ns (sub j)) from hj).ne']
  simp only [centered,share,scoreMean,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

end
end CausalEconometrics.ATT
