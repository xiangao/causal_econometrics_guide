import ProfileInference.BackdoorTransfer

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {R : ℕ → ℕ → Ω → ℕ} {B : ℕ}
variable {J : Type*} [Fintype J] {f H : S → ℝ} {G : J → S → ℝ}
    {score : (J → ℝ) → S → ℝ}

/-- H bounds the second-order error on a unit ball of coefficient errors.
Only population moments of the fixed score, its gradient and H are used. -/
structure Expansion (P : Measure Ω) (U : ℕ → Ω → S) (score : (J → ℝ) → S → ℝ)
    (f : S → ℝ) (G : J → S → ℝ) (H : S → ℝ) : Prop where
  meas : Measurable (Function.uncurry score)
  mf : Measurable f
  mg : ∀ j, Measurable (G j)
  mh : Measurable H
  third : MemLp (fun w => f (U 0 w)) 3 P
  mg3 : ∀ j, MemLp (fun w => G j (U 0 w)) 3 P
  mh3 : MemLp (fun w => H (U 0 w)) 3 P
  orthogonal : ∀ j, ∫ w, G j (U 0 w) ∂P = 0
  bound : ∀ d, ‖d‖ ≤ 1 → ∀ x, |score d x - f x - ∑ j, d j * G j x| ≤ ‖d‖^2 * H x

def fittedDraw (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → S) (score : (J → ℝ) → S → ℝ)
    (d : ℕ → World Ω B → Fin B → J → ℝ) (n : ℕ) (z : World Ω B) (i : Fin B) :=
  boot R U (score (d n z i)) n z i

variable {d : ℕ → World Ω B → Fin B → J → ℝ}

omit [IsProbabilityMeasure P] in
theorem Expansion.measurable (e : Expansion P U score f G H)
    (h : Seeds P U) (r : Indices P R) (md : ∀ n, Measurable (d n)) (n : ℕ) :
    Measurable (fittedDraw R U score d n) := by
  apply Measurable.of_eval
  intro i
  have m (k : ℕ) : Measurable (fun z : World Ω B => rows R U n z i k) := by
    have m' : Measurable (fun p : Ω × ℕ => U p.2 p.1) :=
      measurable_from_prod_countable_left fun j => h.meas j
    exact m'.comp (measurable_fst.prodMk (((r.seeds n).meas k).comp
      ((measurable_pi_apply i).comp measurable_snd)))
  exact (Finset.measurable_fun_sum (Finset.range n) fun k _ =>
    e.meas.comp ((((measurable_pi_apply i).comp (md n))).prodMk (m k))).div_const _

omit [IsProbabilityMeasure P] in
theorem Expansion.sampleBound (e : Expansion P U score f G H)
    (R : ℕ → ℕ → Ω → ℕ) (n : ℕ) (z : World Ω B) (i : Fin B) (hd : ‖d n z i‖ ≤ 1) :
    |fittedDraw R U score d n z i - boot R U f n z i -
      ∑ j, d n z i j * boot R U (G j) n z i| ≤ ‖d n z i‖^2 * boot R U H n z i := by
  let a := d n z i
  let x := rows R U n z i
  have b := (Finset.abs_sum_le_sum_abs (fun k => score a (x k) - f (x k) -
    ∑ j, a j * G j (x k)) (Finset.range n)).trans
      (Finset.sum_le_sum fun k _ => e.bound a hd (x k))
  have eq : ∑ k ∈ Finset.range n, ∑ j, a j * G j (x k) =
      ∑ j, a j * ∑ k ∈ Finset.range n, G j (x k) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,eq,← Finset.mul_sum] at b
  simp only [fittedDraw,boot,avg,← mul_div_assoc,← Finset.sum_div,← sub_div,abs_div,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right b (by positivity)

/-- d records fitted minus true coefficients in the same resample that
supplies the score. No independence between the fit and its rows. -/
structure Accuracy (P : Measure Ω) (d : ℕ → World Ω B → Fin B → J → ℝ) : Prop where
  meas : ∀ n, Measurable (d n)
  small : ∀ i, TendstoInMeasure (repeated P B) (fun n z => d n z i) atTop 0
  rate : ∀ i, TendstoInMeasure (repeated P B) (fun n z => root n * ‖d n z i‖^2) atTop 0

theorem scaledBounds {x y z s a b : ℝ} (h : |x-y-z| ≤ a*b) (p : 0 ≤ s) (c : ℝ) :
    s*z - (a*(s*(b-c)) + s*a*c) ≤ s*(x-y) ∧
    s*(x-y) ≤ s*z + (a*(s*(b-c)) + s*a*c) := by
  obtain ⟨l,u⟩ := abs_le.mp h
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left u p]

set_option maxHeartbeats 600000 in
theorem Expansion.close (e : Expansion P U score f G H)
    (h : Seeds P U) (r : Indices P R) (a : Accuracy P d) (i : Fin B) :
    TendstoInMeasure (repeated P B) (fun n z => root n *
      (fittedDraw R U score d n z i - boot R U f n z i)) atTop 0 := by
  have md (n) : Measurable (fun z => d n z i) := (measurable_pi_apply i).comp (a.meas n)
  have tiny {g : (J → ℝ) → ℝ} (cg : Continuous g) (zg : g 0 = 0) :
      TendstoInMeasure (repeated P B) (fun n z => g (d n z i)) atTop 0 := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (cg.measurable.comp (md n)).aestronglyMeasurable)).mpr
    intro ns inc
    obtain ⟨s,hs,lim⟩ := ((a.small i).comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s,hs,?_⟩
    filter_upwards [lim] with z hz
    simpa only [Function.comp_def,Pi.zero_apply,zg] using (cg.tendsto _).comp hz
  have first (j : J) : TendstoInMeasure (repeated P B)
      (fun n z => d n z i j * (root n * boot R U (G j) n z i)) atTop 0 := by
    have l := negligibleProduct (Y := fun n z => d n z i j) h r (e.mg j) (e.mg3 j) i
      (fun n => (measurable_pi_apply j).comp (md n)) (tiny (g := fun y => y j) (continuous_apply j) rfl)
    simpa only [e.orthogonal,sub_zero,Function.comp_def] using l
  have second := negligibleProduct (Y := fun n z => ‖d n z i‖^2) h r e.mh e.mh3 i
    (fun n => ((md n).norm.pow_const 2)) (tiny (g := fun x => ‖x‖^2) (by fun_prop) (by simp))
  have m0 (n) : Measurable (boot (B := B) R U f n) := by
    have obs : Study P U (fun s (_ : Unit) => f s) :=
      ⟨h,Measurable.of_eval (fun _ => e.mf),memLp_pi_iff.mpr fun _ => e.third⟩
    apply Measurable.of_eval
    intro j
    have m := (unitProj.continuous.measurable.comp (obs.resampleMeas r n)).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd) :
        Measurable (fun z : World Ω B => (z.1,z.2 j)))
    simpa [Function.comp_def,unitProj,resample,boot,avg,rows,div_eq_inv_mul] using m
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (measurable_const.mul
    (((measurable_pi_apply i).comp (e.measurable h r a.meas n)).sub
      ((measurable_pi_apply i).comp (m0 n)))).aestronglyMeasurable)).mpr
  intro ns inc
  obtain ⟨s,hs,lin⟩ := ProfileInference.simultaneous _ _ first ns inc
  obtain ⟨t,ht,quad⟩ := (second.comp (inc.comp hs).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨u,hu,rate⟩ := ((a.rate i).comp ((inc.comp hs).comp ht).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,small⟩ := ((a.small i).comp (((inc.comp hs).comp ht).comp hu).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s ∘ t ∘ u ∘ v,hs.comp (ht.comp (hu.comp hv)),?_⟩
  filter_upwards [lin,quad,rate,small] with z l q p b
  let k := ns ∘ s ∘ t ∘ u ∘ v
  let L := fun n => ∑ j, d (k n) z i j * (root (k n) * boot R U (G j) (k n) z i)
  have ll : Tendsto L atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,L,k,Function.comp_apply] using tendsto_finsetSum Finset.univ
      (fun j _ => (l j).comp (ht.comp (hu.comp hv)).tendsto_atTop)
  have high := (q.comp (hu.comp hv).tendsto_atTop).add
    ((p.comp hv.tendsto_atTop).mul_const (∫ w, H (U 0 w) ∂P))
  simp only [Pi.zero_apply,zero_mul,add_zero] at high
  have low := ll.sub high
  have up := ll.add high
  rw [sub_zero] at low
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
  all_goals
    filter_upwards [b.norm.eventually (gt_mem_nhds (by simp : ‖(0 : J → ℝ)‖ < 1))] with n hn
    have bn := e.sampleBound (d := d) R (k n) z i hn.le
    have non : 0 ≤ root (k n) := Real.sqrt_nonneg _
    have eql : L n = root (k n) * ∑ j, d (k n) z i j * boot R U (G j) (k n) z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [eql]
  · exact (scaledBounds bn non (∫ w, H (U 0 w) ∂P)).1
  · exact (scaledBounds bn non (∫ w, H (U 0 w) ∂P)).2

end
end CausalEconometrics.Backdoor
