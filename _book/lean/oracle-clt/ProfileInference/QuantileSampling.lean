import ProfileInference.Quantile

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ProfileInference.Quantile
open Influence
noncomputable section

variable {Ω S I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq I]

def pop (P : Measure Ω) (Z : Ω → S) (x : S → I) (v : S → ℝ) (u : I) :=
  ∫ ω, mark x u v (Z ω) ∂P

/-- One arm, with an integrable outcome. Its conditional probability
equals p within each profile of positive population mass. -/
structure Design (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ) (p : I → ℝ) : Prop where
  binary : ∀ r, a r = 0 ∨ a r = 1
  groups : ∀ u, MeasurableSet {r | x r = u}
  assign : Measurable a
  outcome : Measurable y
  moment : Integrable (y ∘ Z) P
  mass : ∀ u, 0 < pop P Z x (fun _ => 1) u
  balance : ∀ u, pop P Z x a u = pop P Z x (fun _ => 1) u * p u

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S} {obs : ℕ → Ω → S}
    {x : S → I} {a y g : S → ℝ} {p q : I → ℝ} {τ : ℝ}

omit [IsProbabilityMeasure P] in
theorem markedLLN (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (groups : ∀ u, MeasurableSet {r | x r = u})
    (v : S → ℝ) (mv : Measurable v) (iv : Integrable (v ∘ obs 0) P) (u : I) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cell n (fun i => x (obs i ω)) (fun i => v (obs i ω)) u)
      atTop (𝓝 (pop P (obs 0) x v u)) := by
  have m := markMeas groups u mv
  have integrable : Integrable (mark x u v ∘ obs 0) P := by
    refine iv.mono (m.comp_aemeasurable (ident 0).aemeasurable_fst).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Function.comp_apply,mark]
    split <;> simp
  exact strong_law_ae_real (fun i => mark x u v ∘ obs i) integrable
    (fun _ _ h => (indep.indepFun h).comp m m) (fun i => (ident i).comp m)

omit [IsProbabilityMeasure P] in
theorem Design.armMoment (law : Design P Z x a y p) (mz : AEMeasurable Z P)
    {v : S → ℝ} (iv : Integrable (v ∘ Z) P) :
    Integrable ((fun r => a r * v r) ∘ Z) P := by
  refine iv.bdd_mul (law.assign.comp_aemeasurable mz).aestronglyMeasurable (c := 1) ?_
  filter_upwards with ω
  rcases law.binary (Z ω) with h|h <;> simp [h]

theorem Design.lossMoment (law : Design P Z x a y p) (mz : AEMeasurable Z P) (t s : ℝ) :
    Integrable ((fun r => a r * loss s (y r) t) ∘ Z) P := by
  apply law.armMoment mz
  have mt : Integrable (fun _ : Ω => t) P := integrable_const _
  have ip : Integrable (fun ω => max 0 (t-y (Z ω))) P := by
    refine (mt.sub law.moment).mono ?_ ?_
    · exact (aemeasurable_const.max (aemeasurable_const.sub
        (law.outcome.comp_aemeasurable mz))).aestronglyMeasurable
    · filter_upwards with ω
      simp only [Pi.sub_apply,Function.comp_apply]
      rcases le_total 0 (t-y (Z ω)) with h|h
      · rw [max_eq_right h]
      · simp [max_eq_left h]
  exact ip.add ((law.moment.sub mt).const_mul s)

theorem Design.slopeMoment (law : Design P Z x a y p) (mz : AEMeasurable Z P)
    (mg : Measurable g) (hs : ∀ r, Slope τ (y r) (q (x r)) (g r)) :
    Integrable ((fun r => a r * g r) ∘ Z) P := by
  apply law.armMoment mz
  refine Integrable.of_bound (mg.comp_aemeasurable mz).aestronglyMeasurable (1+|τ|) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,Function.comp_apply,abs_le]
  constructor <;> linarith [(hs (Z ω)).1,(hs (Z ω)).2.1,le_abs_self τ,neg_le_abs τ]

variable [Fintype I] [Fintype J] [Fintype K]

def popGrad (P : Measure Ω) (Z : Ω → S) (x : S → I) (a g : S → ℝ) (p : I → ℝ) (u : I) :=
  odds (p u) * pop P Z x (fun r => a r * g r) u

def popRisk (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (p : I → ℝ) (τ : ℝ) (q : I → ℝ) :=
  ∑ u, odds (p u) * pop P Z x (fun r => a r * loss τ (y r) (q u)) u

def popBase (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ) (p : I → ℝ) :=
  ∑ u, pop P Z x (fun r => a r * y r) u / p u

/-- The population quantile score equations. Correct conditional
quantiles imply them, but balance against the fitted features suffices. -/
structure Certificate (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (p : I → ℝ) (τ : ℝ) (w : I → K → ℝ) (c : K → ℝ) (g : S → ℝ) : Prop where
  measurable : Measurable g
  slope : ∀ r, Slope τ (y r) (predictor w c (x r)) (g r)
  balance : ∀ j, ∑ u, w u j * popGrad P Z x a g p u = 0

theorem Design.massTotal (law : Design P Z x a y p) (mz : AEMeasurable Z P) :
    ∑ u, pop P Z x (fun _ => 1) u = 1 := by
  have integrable (u : I) : Integrable (fun ω => mark x u (fun _ => 1) (Z ω)) P :=
    Integrable.of_bound ((markMeas law.groups u measurable_const).comp_aemeasurable
      mz).aestronglyMeasurable 1 (Eventually.of_forall fun _ => by unfold mark; split <;> simp)
  unfold pop
  rw [← integral_finsetSum _ (fun i _ => integrable i)]
  simp [mark]

theorem logisticLimit (ns : ℕ → ℕ) (X : ℕ → I) (A : ℕ → ℝ)
    (z : I → J → ℝ) (b : J → ℝ) (β : ℕ → J → ℝ) (mass : I → ℝ)
    (pos : ∀ u, 0 < mass u)
    (freq : ∀ u, Tendsto (fun n => cell (ns n) X (fun _ => 1) u) atTop (𝓝 (mass u)))
    (count : ∀ u, Tendsto (fun n => cell (ns n) X A u) atTop (𝓝 (mass u * prob z b u)))
    (fit : ∀ j, Tendsto (fun n => logitScore X A (ns n) z (β n) j) atTop (𝓝 0))
    (u : I) : Tendsto (fun n => prob z (β n) u) atTop (𝓝 (prob z b u)) := by
  let v := fun n i => cell (ns n) X (fun _ => 1) i * prob z (β n) i - cell (ns n) X A i
  have score (j) : Tendsto (fun n => 1 * ∑ i, z i j * v n i) atTop (𝓝 0) := by
    apply (fit j).congr
    intro n
    rw [one_mul,← groupedScore (ns n) X (fun _ => 1) A (fun i => z i j) (prob z (β n))]
    simp [logitScore]
  obtain ⟨r,small,eq⟩ := scoreCorrection z v (fun _ => 1) score
  let err := fun n i => cell (ns n) X A i - cell (ns n) X (fun _ => 1) i * prob z b i + r n i
  have residual (i) : Tendsto (fun n => err n i) atTop (𝓝 0) := by
    simpa only [err,sub_self,add_zero,one_mul] using
      ((count i).sub ((freq i).mul_const (prob z b i))).add (small i)
  have index := predictorConsistent (fun n => cell (ns n) X (fun _ => 1)) err z β b
    Real.sigmoid Real.sigmoid_strictMono (fun i => ⟨_,pos i,freq i⟩) residual (by
      refine Eventually.of_forall fun n j => ?_
      convert eq n j using 1
      apply Finset.sum_congr rfl
      intro i _
      unfold err v prob
      ring) u
  exact (Real.hasDerivAt_sigmoid _).continuousAt.tendsto.comp index

def target (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (p q : I → ℝ) (L : ℝ) :=
  popBase P Z x a y p + (L-1/L) * popRisk P Z x a y p (level L) q

/-- Only five scalar averages per profile are needed. -/
structure Frequencies (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y g : S → ℝ)
    (q : I → ℝ) (τ : ℝ) (d : ℕ → S) : Prop where
  limit : ∀ u, ∀ v ∈ ({fun _ => (1 : ℝ), a, fun r => a r * y r, fun r => a r * g r,
    fun r => a r * loss τ (y r) (q u)} : Set (S → ℝ)),
    Tendsto (fun n => cell n (x ∘ d) (v ∘ d) u) atTop (𝓝 (pop P Z x v u))

theorem Design.frequencies (law : Design P (obs 0) x a y p)
    (indep : iIndepFun obs P) (ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    (mg : Measurable g) (hs : ∀ r, Slope τ (y r) (q (x r)) (g r)) :
    ∀ᵐ ω ∂P, Frequencies P (obs 0) x a y g q τ (fun i => obs i ω) := by
  have mz := (ident 0).aemeasurable_fst
  have ia : Integrable (a ∘ obs 0) P := Integrable.of_bound
    (law.assign.comp_aemeasurable mz).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rcases law.binary (obs 0 ω) with h|h <;> simp [h])
  have unit := ae_all_iff.mpr (markedLLN indep ident law.groups (fun _ => 1)
    measurable_const (integrable_const _))
  have count := ae_all_iff.mpr (markedLLN indep ident law.groups _ law.assign ia)
  have base := ae_all_iff.mpr (markedLLN indep ident law.groups _ (law.assign.mul law.outcome)
    (law.armMoment mz law.moment))
  have slopes := ae_all_iff.mpr (markedLLN indep ident law.groups _ (law.assign.mul mg)
    (law.slopeMoment mz mg hs))
  have risklim := ae_all_iff.mpr (fun u => markedLLN indep ident law.groups
    (fun r => a r * loss τ (y r) (q u)) (by
      have ma := law.assign
      have my := law.outcome
      unfold loss
      fun_prop) (law.lossMoment mz (q u) τ) u)
  filter_upwards [unit,count,base,slopes,risklim] with ω h1 h2 h3 h4 h5
  constructor
  intro u v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact h1 u
  · exact h2 u
  · exact h3 u
  · exact h4 u
  · exact h5 u

theorem Frequencies.endpoint {d : ℕ → S} (mz : AEMeasurable Z P)
    (z : I → J → ℝ) (b : J → ℝ) (w : I → K → ℝ) (c : K → ℝ)
    (law : Design P Z x a y (prob z b)) (L : ℝ) (hL : 1 ≤ L)
    (cert : Certificate P Z x a y (prob z b) (level L) w c g)
    (fr : Frequencies P Z x a y g (predictor w c) (level L) d)
    (ns : ℕ → ℕ) (inc : StrictMono ns) (β : ℕ → J → ℝ) (γ : ℕ → K → ℝ)
    (fit : ∀ j, Tendsto (fun n => logitScore (x ∘ d) (a ∘ d) (ns n) z (β n) j) atTop (𝓝 0))
    (δ : ℕ → ℝ) (small : Tendsto δ atTop (𝓝 0))
    (near : ∀ᶠ n in atTop, risk (ns n) (x ∘ d) (a ∘ d) (y ∘ d)
        (prob z (β n)) (level L) (predictor w (γ n)) ≤
      risk (ns n) (x ∘ d) (a ∘ d) (y ∘ d) (prob z (β n)) (level L) (predictor w c) + δ n) :
    Tendsto (fun n => upper (ns n) (x ∘ d) (a ∘ d) (y ∘ d) (prob z (β n))
      (predictor w (γ n)) L) atTop
      (𝓝 (target P Z x a y (prob z b) (predictor w c) L)) := by
  let X := x ∘ d
  let A := a ∘ d
  let Y := y ∘ d
  let E := fun n => prob z (β n)
  let Q := predictor w c
  have unit (u) := (fr.limit u (fun _ => 1) (by simp)).comp inc.tendsto_atTop
  have count (u) := (fr.limit u a (by simp)).comp inc.tendsto_atTop
  have probLim := logisticLimit ns X A z b β _ law.mass unit
    (fun u => by rw [← law.balance]; exact count u) fit
  have pos (u) : 0 < prob z b u := Real.sigmoid_pos _
  have opos (e : J → ℝ) (u) : 0 < odds (prob z e u) :=
    div_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _)
  have op (u) : Tendsto (fun n => odds (E n u)) atTop (𝓝 (odds (prob z b u))) :=
    (tendsto_const_nhds.sub (probLim u)).div (probLim u) (pos u).ne'
  have denom : Tendsto (fun n => ipw (ns n) X A (fun _ => 1) (E n)) atTop (𝓝 1) := by
    have sum := tendsto_finsetSum Finset.univ (fun u _ => (count u).div (probLim u) (pos u).ne')
    have eq (u) : pop P Z x a u / prob z b u = pop P Z x (fun _ => 1) u := by
      rw [law.balance,mul_div_cancel_right₀ _ (pos u).ne']
    simp only [eq,law.massTotal mz] at sum
    simpa only [ipw,mul_one] using! sum
  have base : Tendsto (fun n => ipw (ns n) X A Y (E n)) atTop
      (𝓝 (popBase P Z x a y (prob z b))) :=
    tendsto_finsetSum Finset.univ fun u _ =>
      ((fr.limit u (fun r => a r * y r) (by simp)).comp inc.tendsto_atTop).div (probLim u) (pos u).ne'
  have bench : Tendsto (fun n => risk (ns n) X A Y (E n) (level L) Q) atTop
      (𝓝 (popRisk P Z x a y (prob z b) (level L) Q)) :=
    tendsto_finsetSum Finset.univ fun u _ => (op u).mul
      ((fr.limit u (fun r => a r * loss (level L) (y r) (Q u)) (by simp [Q])).comp inc.tendsto_atTop)
  let C := fun u => odds (prob z b u) * pop P Z x a u * min (level L) (1-level L)
  have cpos (u) : 0 < C u := by
    unfold C
    rw [law.balance]
    exact mul_pos (mul_pos (opos b _) (mul_pos (law.mass _) (pos _))) (levelInterior hL)
  have nonneg (i) : 0 ≤ A i := by
    rcases law.binary (d i) with h|h <;> simp [A,h]
  have lim := fittedRiskLimit ns X A Y (g ∘ d) E (fun n => predictor w (γ n)) Q
    (popGrad P Z x a g (prob z b)) C (level L) _ δ nonneg
    (fun n u => (opos _ u).le) (levelInterior hL) cpos
    (fun u => ((op u).mul (count u)).mul_const _)
    (fun u => (op u).mul ((fr.limit u (fun r => a r * g r) (by simp)).comp inc.tendsto_atTop))
    bench (fun i => cert.slope (d i)) (fun n => balancedChange w _ cert.balance (γ n) c)
    small near
  have result := (base.add (lim.const_mul (L-1/L))).div denom one_ne_zero
  rw [div_one] at result
  exact result.congr (fun n => (upperEq _ _ _ _ _ _ _ (fun _ => Real.sigmoid_pos _) hL).symm)

end
end CausalEconometrics.ProfileInference.Quantile
