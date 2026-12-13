import ProfileInference.SolverRate
import ProfileInference.Transfer
import ProfileInference.RegressionCoverage

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference
noncomputable section

variable {Ω I J K : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] [Fintype J] [Fintype K]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ} {L : ℝ}
    {r l : ℕ → (I → ℝ) → Solution J K}

/-- On a failed fit assign a tolerance of at least one. Thus the
failure probability must vanish, but success need not hold surely. -/
def Precision (P : Measure Ω) (U : ℕ → Ω → ℝ) (z : I → J → ℝ) (x : I → K → ℝ)
    (a y : I → ℝ) (L : ℝ) (p : I → ℝ) (r : ℕ → (I → ℝ) → Solution J K) :=
  ∃ ε, Bootstrap.Negligible P U p ε ∧
    ∀ n q, Accurate z x a y L (r n q) q (ε n q) ∨ 1 ≤ ε n q

def result (z : I → J → ℝ) (x : I → K → ℝ) (a y : I → ℝ) (L : ℝ)
    (r : ℕ → (I → ℝ) → Solution J K) (n : ℕ) (q : I → ℝ) :=
  numerical z x a y L (r n q) q

/-- A deterministic stopping rule need only work on a neighborhood of
the population law. Tables outside it may receive arbitrary defaults. -/
theorem Precision.ofLocal (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    {δ : ℕ → ℝ} (rate : Tendsto (fun n => Bootstrap.root n * δ n) atTop (𝓝 0))
    (near : ∀ᶠ v in (atTop : Filter ℕ) ×ˢ 𝓝 p,
      Accurate z x a y L (r v.1 v.2) v.2 (δ v.1)) :
    Precision P U z x a y L p r := by
  classical
  let ε := fun n q => if Accurate z x a y L (r n q) q (δ n) then δ n else 1
  refine ⟨ε,?_,?_⟩
  · have zero : Bootstrap.Negligible P U p (fun _ _ => 0) := by
      intro q _ _
      simp only [mul_zero]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)
    apply zero.transfer h hp
    intro k t hk lim _
    apply (rate.comp hk.tendsto_atTop).congr'
    filter_upwards [(hk.tendsto_atTop.prodMk lim).eventually near] with i hi
    exact congrArg (Bootstrap.root (k i) * ·) (ite_eq_left hi).symm
  · intro n q
    unfold ε
    split
    · exact Or.inl ‹_›
    · exact Or.inr le_rfl

theorem Precision.close (ok : Precision P U z x a y L p r)
    (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (ref : Reference z x a y L p) :
    Bootstrap.Negligible P U p (fun n t => result z x a y L r n t - endpoint z x a y L t) := by
  obtain ⟨ε,small,pass⟩ := ok
  apply small.transfer h hp
  intro k t hk lim tol
  have top : Tendsto Bootstrap.root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact solverRate (r := fun i => r (k i) (t i)) (ε := fun i => ε (k i) (t i))
    design ref lim (fun i => Real.sqrt_nonneg _) (top.comp hk.tendsto_atTop) tol
    (Eventually.of_forall fun _ => pass _ _)

/-- Coverage concerns the numerical resamples themselves. Both signed
fits may use the same estimated propensity and the same resampling rows. -/
theorem numericalCoverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (design : Design z a p) (lo : Reference z x a (-y) L p) (hi : Reference z x a y L p)
    (left : Precision P U z x a (-y) L p l) (right : Precision P U z x a y L p r)
    (vl : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (-(endpoint z x a (-y) L)) p) ≠ 0)
    (vu : Bootstrap.spread P U (Bootstrap.category p) (fderiv ℝ (endpoint z x a y L) p) ≠ 0) :
    Bootstrap.NumericalGuarantees P U p (-(endpoint z x a (-y) L p)) (endpoint z x a y L p)
      (-(result z x a (-y) L l)) (result z x a y L r) :=
  Bootstrap.transferCoverage (F := -(endpoint z x a (-y) L)) h hp lo.smooth.neg hi.smooth
    (left.close h hp design lo).neg (right.close h hp design hi) vl vu

variable {H : Type*} [Fintype H] [DecidableEq H] {f : I → H}
    {X : H → K → ℝ} {Z : H → J → ℝ}

omit [LinearOrder I] [LocallyFiniteOrderBot I] [Fintype J] in
theorem Specified.benchmark (fit : Specified f X a y L p)
    (pos : ∀ i, 0 < p i) (bin : ∀ i, a i = 0 ∨ a i = 1)
    (E : I → (J → ℝ) → ℝ) (d : J → ℝ)
    (shares : ∀ b, ∃ s : H → ℝ, (∀ i, E i b = s (f i)) ∧ ∀ u, 0 ≤ Quantile.odds (s u)) :
    Benchmark E (X ∘ f) a y L p d := by
  rcases fit with eq|⟨b,ok⟩
  · exact ⟨0,Eventually.of_forall fun _ => Or.inl eq⟩
  choose k hk jump using ok
  have all := eventually_all.mpr (fun u => jumpPersists (jump u) pos bin)
  have fst : Tendsto Prod.fst (𝓝 (p,d)) (𝓝 p) := continuous_fst.continuousAt
  refine ⟨b,?_⟩
  filter_upwards [fst.eventually all] with v hv
  obtain ⟨s,hs,nn⟩ := shares v.2
  let e := fun i (_ : I → ℝ) => E i v.2
  refine Or.inr ?_
  intro c
  have eq := groupedObjective (e := e) (p := v.1) (a := a) hs X y (Quantile.level L)
  change objective _ _ _ (weights e a v.1) b ≤ objective _ _ _ (weights e a v.1) c
  rw [eq,eq]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (nn u)
  rw [hk]
  by_cases hit : predictor X c u = y (k u)
  · rw [hit]
  · exact ((hv u).minimum hit).le

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem specifiedReference (design : Design (Z ∘ f) a p) (hL : 1 ≤ L)
    (tr : Specified f X a y L p) (co : Specified f X (1-a) (-y) L p) :
    Reference (Z ∘ f) (X ∘ f) a y L p := by
  have pos (d : J → ℝ) (u) : 0 < prob Z d u := Real.sigmoid_pos _
  have less (d : J → ℝ) (u) : prob Z d u < 1 := Real.sigmoid_lt_one _
  refine ⟨hL,specifiedSmooth design tr co,
    tr.benchmark design.positive design.binary _ _ ?_,
    co.benchmark design.positive design.second.binary _ _ ?_⟩
  · intro d
    exact ⟨prob Z d,fun _ => rfl,fun u => div_nonneg (sub_nonneg.mpr (less d u).le) (pos d u).le⟩
  · intro d
    exact ⟨fun u => 1-prob Z d u,fun _ => rfl,fun u =>
      div_nonneg (sub_nonneg.mpr (sub_le_self _ (pos d u).le)) (sub_nonneg.mpr (less d u).le)⟩

variable [Nonempty I]

theorem numericalSpecifiedCoverage (h : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ)
    (pos : ∀ i, 0 < p i) (rank : Function.Injective (predictor (z ∘ f)))
    (bin : ∀ i, a i = 0 ∨ a i = 1) (tr : ∃ i, a i = 1) (co : ∃ i, a i = 0)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      Bootstrap.total (Bootstrap.selected f a u) p < Bootstrap.total (Bootstrap.group f u) p)
    {d : J → ℝ} (truth : ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (hL : 1 ≤ L)
    (ty : Specified f x a y L p) (tn : Specified f x a (-y) L p)
    (cy : Specified f x (1-a) y L p) (cn : Specified f x (1-a) (-y) L p)
    (left : Precision P U (z ∘ f) (x ∘ f) a (-y) L p l)
    (right : Precision P U (z ∘ f) (x ∘ f) a y L p r)
    (vl : Bootstrap.spread P U (Bootstrap.category p)
      (fderiv ℝ (-(endpoint (z ∘ f) (x ∘ f) a (-y) L)) p) ≠ 0)
    (vu : Bootstrap.spread P U (Bootstrap.category p)
      (fderiv ℝ (endpoint (z ∘ f) (x ∘ f) a y L) p) ≠ 0) :
    Bootstrap.NumericalGuarantees P U p
      (-(Bootstrap.endpoint f a (-y) L p)) (Bootstrap.endpoint f a y L p)
      (-(result (z ∘ f) (x ∘ f) a (-y) L l)) (result (z ∘ f) (x ∘ f) a y L r) := by
  have design : Design (z ∘ f) a p :=
    ⟨⟨pos,rank,d,trueScore truth (fun u => (overlap u).1.trans (overlap u).2)⟩,bin,tr,co⟩
  have cy' : Specified f x (1-a) (-(-y)) L p := by rwa [neg_neg]
  rw [← endpointAgreement design hL overlap truth tn cy',
    ← endpointAgreement design hL overlap truth ty cn]
  exact numericalCoverage h hp design (specifiedReference design hL tn cy')
    (specifiedReference design hL ty cn) left right vl vu

end
end CausalEconometrics.Regression
