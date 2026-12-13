import ProfileInference.EntropyDifferences

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Bootstrap
noncomputable section

variable {I J Ω : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p y : I → ℝ}
    {r : Rule I J}

def result (x : I → J → ℝ) (a : I → ℝ) (r : Rule I J) (n : ℕ) (q : I → ℝ) :=
  targetMean x a q (r n q)

def statistic (full : Bool) (x : I → J → ℝ) (a y : I → ℝ)
    (D : (J → ℝ) → I → J → ℝ) (v : Input I J) := sandwich full x (D v.2.1) a y v.1 v.2

def varianceAt (full : Bool) (x : I → J → ℝ) (a y : I → ℝ) (r : Rule I J)
    (D : (J → ℝ) → I → J → ℝ) (n : ℕ) (q : I → ℝ) :=
  statistic full x a y D (q,r n q)

def working (full : Bool) (x : I → J → ℝ) (a y p : I → ℝ) (D : (J → ℝ) → I → J → ℝ) :=
  statistic full x a y D (p,rootFit x a y p)

theorem smallErrors {e : ℕ → Fit J} (lim : Tendsto (fun i => size (e i)) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  have b : Tendsto (fun i => ‖(e i).1‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (norm_nonneg _)) lim
  have c : Tendsto (fun i => (e i).2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) lim)
  have t : Tendsto (fun i => (e i).1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq (norm_nonneg _)] using b.sqrt
  exact t.prodMk_nhds c

variable [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}

def Precision (P : Measure Ω) (U : ℕ → Ω → ℝ) (x : I → J → ℝ) (a y p : I → ℝ)
    (r : Rule I J) :=
  TendstoInMeasure P (fun n ω =>
    let q := table U p n ω
    root n * size (errors x a y q (r n q))) atTop 0

theorem Precision.transfer {A : ℕ → (I → ℝ) → ℝ} {t : ℝ}
    (small : Precision P U x a y p r) (sample : UniformSeeds P U) (hp : Weights p)
    (rule : ∀ (k : ℕ → ℕ) (q : ℕ → I → ℝ), Tendsto q atTop (𝓝 p) →
      Tendsto (fun i => root (k i) * size (errors x a y (q i) (r (k i) (q i)))) atTop (𝓝 0) →
      Tendsto (fun i => errors x a y (q i) (r (k i) (q i))) atTop (𝓝 0) →
      Tendsto (fun i => A (k i) (q i)) atTop (𝓝 t)) :
    TendstoInMeasure P (fun n ω => A n (table U p n ω)) atTop (fun _ => t) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (tableStatistic (sample.tableMeas p n) (tableRational U p n) (A n)).aestronglyMeasurable)).mpr
  intro k inc
  obtain ⟨l,hl,sub⟩ := (TendstoInMeasure.comp small inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [sample.law hp,sub] with ω path diff
  have top := (inc.comp hl).tendsto_atTop
  have div : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact rule (k ∘ l) (fun i => table U p (k (l i)) ω) (path.comp top) diff
    (smallErrors (ProfileInference.unscale (div.comp top) diff))

theorem accurate (h : Model x a p) (sample : UniformSeeds P U) (hp : Weights p)
    (small : Precision P U x a y p r) :
    TendstoInMeasure P (fun n ω => root n *
      (result x a r n (table U p n ω) - effect x a y (table U p n ω))) atTop 0 := by
  obtain ⟨C,_,bound⟩ := errorBound h y
  apply small.transfer (A := fun n q => root n * (result x a r n q - effect x a y q))
    (t := 0) sample hp
  intro k q lim tol res
  have ub := tol.const_mul C
  rw [mul_zero] at ub
  apply squeeze_zero_norm' _ ub
  filter_upwards [(lim.prodMk_nhds res).eventually bound] with i hi
  have nn : 0 ≤ root (k i) := Real.sqrt_nonneg _
  rw [norm_mul,Real.norm_of_nonneg nn,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hi (r (k i) (q i)) rfl) nn

variable {D : (J → ℝ) → I → J → ℝ}

structure Regular (x : I → J → ℝ) (a p : I → ℝ) (D : (J → ℝ) → I → J → ℝ) : Prop where
  stable : ContinuousAt D (tilt x a p)
  rank : (cross (D (tilt x a p)) x (controlMass x a p (tilt x a p))).IsInvertible

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem analytic (h : Model x a p) : Regular x a p (fun _ => x) :=
  ⟨continuousAt_const,h.localFit.2.self_of_nhds.2⟩

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem finiteDifference {ε : ℝ} (pos : 0 < ε)
    (rank : (cross (difference x ε (tilt x a p)) x (controlMass x a p (tilt x a p))).IsInvertible) :
    Regular x a p (difference x ε) :=
  ⟨(differenceContinuous x pos).continuousAt,rank⟩

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem stableAt (h : Model x a p) (y : I → ℝ) (jac : Regular x a p D) (full : Bool) :
    ContinuousAt (statistic full x a y D)
      (p,rootFit x a y p) := by
  have sd : ContinuousAt (fun v : Input I J => D v.2.1) (p,rootFit x a y p) :=
    jac.stable.comp (f := fun v : Input I J => v.2.1) continuousAt_snd.fst
  exact sandwichContinuous (x := x) (a := a) (v := (p,rootFit x a y p)) (q := Prod.fst)
    (c := Prod.snd) y full continuousAt_fst continuousAt_snd sd h.mass h.first
    h.localFit.2.self_of_nhds.2 jac.rank

omit [LinearOrder I] [LocallyFiniteOrderBot I] in
theorem fitLimit (h : Model x a p) {q : ℕ → I → ℝ} {c : ℕ → Fit J}
    (lim : Tendsto q atTop (𝓝 p))
    (res : Tendsto (fun i => errors x a y (q i) (c i)) atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 (rootFit x a y p)) := by
  have pair := lim.prodMk_nhds res
  rw [← recoverZero]
  apply ((properties h y).1.continuousAt.tendsto.comp pair).congr'
  filter_upwards [pair.eventually (properties h y).2.2] with i hi
  exact hi (c i) rfl

theorem statisticLimit (h : Model x a p) (sample : UniformSeeds P U) (hp : Weights p)
    (small : Precision P U x a y p r) {F : Input I J → ℝ} (sm : ContinuousAt F (p,rootFit x a y p)) :
    TendstoInMeasure P (fun n ω => F (table U p n ω,r n (table U p n ω))) atTop
      (fun _ => F (p,rootFit x a y p)) := by
  apply small.transfer (A := fun n q => F (q,r n q)) sample hp
  intro k q lim _ res
  have fit := fitLimit h (c := fun i => r (k i) (q i)) lim res
  exact sm.tendsto.comp (lim.prodMk_nhds fit)

theorem consistent (h : Model x a p) (sample : UniformSeeds P U) (hp : Weights p)
    (small : Precision P U x a y p r) (jac : Regular x a p D) (full : Bool) :
    TendstoInMeasure P (fun n ω => varianceAt full x a y r D n (table U p n ω)) atTop
      (fun _ => working full x a y p D) := by
  exact statisticLimit h sample hp small (stableAt h y jac full)

end
end CausalEconometrics.Entropy.Joint
