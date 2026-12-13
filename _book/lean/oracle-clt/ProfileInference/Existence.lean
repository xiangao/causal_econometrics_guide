import ProfileInference.Equations

open Filter Real
open scoped Topology
namespace CausalEconometrics.ProfileInference
open Influence
noncomputable section

/-- The derivative of the negative log likelihood for one observation. -/
def logLoss (a t : ℝ) := log (1 + exp t) - a * t

theorem logLossDeriv (a t : ℝ) : HasDerivAt (logLoss a) (sigmoid t - a) t := by
  have deriv := (((hasDerivAt_exp t).const_add 1).log (by positivity)).sub
    ((hasDerivAt_id' t).const_mul a)
  have eq : exp t / (1 + exp t) = sigmoid t := by
    rw [sigmoid_def,exp_neg]
    have pos := exp_pos t
    field_simp
    ring
  simpa only [eq,mul_one] using! deriv

private theorem logLossStepOrdered (a l r : ℝ) (lt : l < r) :
    ∃ t ∈ Set.Ioo l r, logLoss a r - logLoss a l = (r-l) * (sigmoid t - a) := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (logLoss a) (fun u => sigmoid u - a) lt
    (fun z _ => (logLossDeriv a z).continuousAt.continuousWithinAt) (fun z _ => logLossDeriv a z)
  exact ⟨t,ht,by rw [h,mul_div_cancel₀ _ (sub_pos.mpr lt).ne']⟩

private theorem probMove (a b : ℝ) : |sigmoid b - sigmoid a| ≤ |b-a| := by
  let δ := min (min (sigmoid a) (1-sigmoid a)) (min (sigmoid b) (1-sigmoid b))
  have pos : 0 < δ := lt_min (lt_min (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _)))
    (lt_min (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _)))
  have h : δ ≤ min (sigmoid a) (1-sigmoid a) := min_le_left _ _
  have g : δ ≤ min (sigmoid b) (1-sigmoid b) := min_le_right _ _
  exact (logisticSlope pos ⟨(le_min_iff.mp h).1,by linarith [(le_min_iff.mp h).2]⟩
    ⟨(le_min_iff.mp g).1,by linarith [(le_min_iff.mp g).2]⟩).2

theorem logLossStep (a t h : ℝ) :
    logLoss a (t+h) ≤ logLoss a t + h * (sigmoid t - a) + h^2 := by
  suffices aux : ∃ r, |r-t| ≤ |h| ∧ logLoss a (t+h) - logLoss a t = h * (sigmoid r - a) by
    obtain ⟨r,hr,eq⟩ := aux
    have bound : h * (sigmoid r - sigmoid t) ≤ |h| * |h| := (le_abs_self (h * (sigmoid r - sigmoid t))).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((probMove t r).trans hr) (abs_nonneg h))
    rw [← sq,sq_abs] at bound
    linarith
  rcases lt_trichotomy t (t+h) with lt|eq|gt
  · obtain ⟨r,hr,he⟩ := logLossStepOrdered a t (t+h) lt
    exact ⟨r,by rw [abs_of_pos (by linarith [hr.1] : 0 < r-t),abs_of_pos (by linarith : 0 < h)]
                linarith [hr.2],by simpa using he⟩
  · exact ⟨t,by simp,by rw [← eq,show h = 0 by linarith]; ring⟩
  · obtain ⟨r,hr,he⟩ := logLossStepOrdered a (t+h) t gt
    exact ⟨r,by rw [abs_of_neg (by linarith [hr.2] : r-t < 0),abs_of_neg (by linarith : h < 0)]
                linarith [hr.1],by linarith⟩

variable {J : Type*} [Fintype J]

/-- Any function bounded below with a uniform quadratic upper bound
along coordinates admits arbitrarily small simultaneous scores. We do
not need a minimizer or a nonsingular Hessian. -/
theorem smallGradient {B : Type*} [Nonempty B] (loss : B → ℝ)
    (lower : ∀ b, 0 ≤ loss b) (g : B → J → ℝ) (C : J → ℝ)
    (move : ∀ b j h, ∃ c, loss c ≤ loss b + h * g b j + h^2 * C j)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ b, ∀ j, |g b j| < ε := by
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  let M := max D 1
  have mpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let δ := ε / (2*M)
  have dpos : 0 < δ := by unfold δ; positivity
  have hδ : δ * (2*M) = ε := div_mul_cancel₀ _ (by positivity)
  let lo := sInf (Set.range loss)
  have bound (c) : lo ≤ loss c :=
    csInf_le ⟨0,by rintro _ ⟨b,rfl⟩; exact lower b⟩ (Set.mem_range_self c)
  obtain ⟨_,⟨b,rfl⟩,near⟩ := exists_lt_of_csInf_lt (Set.range_nonempty loss)
    (show lo < lo + δ^2 * M from lt_add_of_pos_right _ (by positivity))
  refine ⟨b,fun j => ?_⟩
  have hj : C j ≤ M := (hD (Set.mem_range_self j)).trans (le_max_left _ _)
  have size := mul_le_mul_of_nonneg_left hj (sq_nonneg δ)
  have eq := congrArg (δ * ·) hδ
  apply abs_lt.mpr
  constructor
  · obtain ⟨c,hc⟩ := move b j δ
    apply lt_of_mul_lt_mul_left _ dpos.le
    nlinarith [bound c]
  · obtain ⟨c,hc⟩ := move b j (-δ)
    apply lt_of_mul_lt_mul_left _ dpos.le
    nlinarith [bound c]

/-- Average loss for a fixed design. -/
def risk (n : ℕ) (X : ℕ → J → ℝ) (loss : ℕ → ℝ → ℝ) (b : J → ℝ) :=
  scoreMean n (fun i => loss i (predictor X b i))

def gradient (n : ℕ) (X : ℕ → J → ℝ) (g : ℕ → ℝ → ℝ) (b : J → ℝ) (j : J) :=
  scoreMean n (fun i => X i j * g i (predictor X b i))

theorem regressionExists (n : ℕ) (X : ℕ → J → ℝ) (loss g : ℕ → ℝ → ℝ)
    (lower : ∀ i t, 0 ≤ loss i t)
    (step : ∀ i t h, loss i (t+h) ≤ loss i t + h * g i t + h^2)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ b, ∀ j, |gradient n X g b j| < ε := by
  classical
  apply smallGradient (risk n X loss)
    (fun _ => div_nonneg (Finset.sum_nonneg (fun i _ => lower i _)) (Nat.cast_nonneg _))
    (gradient n X g) (fun j => scoreMean n (fun i => (X i j)^2)) _ ε pos
  intro b j h
  let c := fun k => b k + if k = j then h else 0
  have eq (i) : predictor X c i = predictor X b i + h * X i j := by
    simp [predictor,c,add_mul,Finset.sum_add_distrib,ite_mul]
  refine ⟨c,?_⟩
  simp only [risk,gradient,scoreMean,← mul_div_assoc,← add_div,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  rw [eq]
  convert step i (predictor X b i) (h*X i j) using 1
  ring

/-- A countable search makes the selected coefficients measurable in
the observations. The strict test defines an open set of coefficients. -/
theorem measurableRegression {S : Type*} [MeasurableSpace S]
    (n : ℕ) (X : S → ℕ → J → ℝ) (loss g : S → ℕ → ℝ → ℝ)
    (lower : ∀ d i t, 0 ≤ loss d i t)
    (step : ∀ d i t h, loss d i (t+h) ≤ loss d i t + h * g d i t + h^2)
    (cont : ∀ d i, Continuous (g d i))
    (meas : ∀ b j, Measurable (fun d => gradient n (X d) (g d) b j))
    (ε : ℝ) (pos : 0 < ε) :
    ∃ b : S → J → ℝ, Measurable b ∧ ∀ d j, |gradient n (X d) (g d) (b d) j| < ε := by
  classical
  let seq := TopologicalSpace.denseSeq (J → ℝ)
  let good := fun d k => ∀ j, |gradient n (X d) (g d) (seq k) j| < ε
  have existsGood (d) : ∃ k, good d k := by
    apply (TopologicalSpace.denseRange_denseSeq (J → ℝ)).exists_mem_open
      (s := {b | ∀ j, |gradient n (X d) (g d) b j| < ε})
    · rw [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro j
      apply isOpen_lt _ continuous_const
      unfold gradient scoreMean predictor
      fun_prop (disch := exact cont d _)
    · exact regressionExists n (X d) (loss d) (g d) (lower d) (step d) ε pos
  have event (k) : MeasurableSet {d | good d k} := by
    unfold good
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    simpa only [Real.norm_eq_abs] using measurableSet_lt (meas (seq k) j).norm (measurable_const (a := ε))
  exact ⟨fun d => seq (Nat.find (existsGood d)),
    (measurable_of_countable seq).comp (measurable_find existsGood event),
    fun d => Nat.find_spec (existsGood d)⟩

theorem logLossNonneg {a : ℝ} (binary : a = 0 ∨ a = 1) (t : ℝ) :
    0 ≤ logLoss a t := by
  unfold logLoss
  rcases binary with rfl|rfl
  · simpa using Real.log_nonneg (show 1 ≤ 1 + exp t by linarith [exp_pos t])
  · have h := Real.log_le_log (exp_pos t) (show exp t ≤ 1 + exp t by linarith)
    rw [log_exp] at h
    linarith

variable {S I L : Type*} [MeasurableSpace S] [Fintype I] [DecidableEq I] [Fintype L]
    {x : S → I} {a y : S → ℝ}

omit [Fintype I] [DecidableEq I] in
/-- A separating direction makes the directional score strictly negative
at every finite coefficient vector. -/
theorem separationScore (n : ℕ) (pos : 0 < n) (x : ℕ → I) (a : ℕ → ℝ)
    (z : I → J → ℝ) (dir : J → ℝ)
    (sep : ∀ i < n, (a i = 1 ∧ 0 < predictor z dir (x i)) ∨
      (a i = 0 ∧ predictor z dir (x i) < 0)) (b : J → ℝ) :
    ∑ j, dir j * logitScore x a n z b j < 0 := by
  simp only [logitScore,scoreMean,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  apply div_neg_of_neg_of_pos _ (by exact_mod_cast pos)
  rw [Finset.sum_comm]
  apply Finset.sum_neg _ (Finset.nonempty_range_iff.mpr pos.ne')
  intro i hi
  simp only [← mul_assoc,← Finset.sum_mul]
  change predictor z dir (x i) * (prob z b (x i) - a i) < 0
  rcases sep i (Finset.mem_range.mp hi) with ⟨h,lt⟩|⟨h,lt⟩
  · rw [h]
    exact mul_neg_of_pos_of_neg lt (sub_neg.mpr (sigmoid_lt_one _))
  · rw [h,sub_zero]
    exact mul_neg_of_neg_of_pos lt (sigmoid_pos _)

omit [Fintype I] [DecidableEq I] in
theorem separationNoExact (n : ℕ) (pos : 0 < n) (x : ℕ → I) (a y : ℕ → ℝ)
    (z : I → J → ℝ) (w : I → L → ℝ) (dir : J → ℝ)
    (sep : ∀ i < n, (a i = 1 ∧ 0 < predictor z dir (x i)) ∨
      (a i = 0 ∧ predictor z dir (x i) < 0)) (b : J → ℝ) (c d : L → ℝ) :
    ¬ RowEquations x a y n z w b c d := by
  intro sol
  have lt := separationScore n pos x a z dir sep b
  simp [logitScore,scoreMean,sol.logit] at lt

theorem featureMeasurable (groups : ∀ u, MeasurableSet {r | x r = u}) (f : I → ℝ) :
    Measurable (fun r => f (x r)) := by
  have eq : (fun r => f (x r)) = fun r => ∑ u, mark x u (fun _ => f u) r := by
    funext r
    simp [mark]
  rw [eq]
  exact Finset.measurable_fun_sum _ (fun u _ => markMeas groups u measurable_const)

def interactionDesign (w : I → L → ℝ) (u : I) (t : ℝ) : L ⊕ L → ℝ :=
  Sum.elim (w u) (fun j => t * w u j)

/-- Both fits exist measurably, including in samples with separation,
missing arms or redundant features. The score tolerance is positive. -/
theorem measurableFits (groups : ∀ u, MeasurableSet {r | x r = u})
    (binary : ∀ r, a r = 0 ∨ a r = 1) (ma : Measurable a) (my : Measurable y)
    (z : I → J → ℝ) (w : I → L → ℝ) (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ (β : (ℕ → S) → J → ℝ) (base shift : (ℕ → S) → L → ℝ),
      Measurable β ∧ Measurable base ∧ Measurable shift ∧ ∀ d,
      WithinTolerance (x ∘ d) (a ∘ d) (y ∘ d) n z w (β d) (base d) (shift d) ε := by
  let Z := fun (d : ℕ → S) i => z (x (d i))
  let W := fun (d : ℕ → S) i => interactionDesign w (x (d i)) (a (d i))
  have mz (i j) : Measurable (fun d => Z d i j) :=
    (featureMeasurable groups (fun u => z u j)).comp (measurable_pi_apply i)
  have mw (i j) : Measurable (fun d => W d i j) := by
    cases j with
    | inl j => exact (featureMeasurable groups (fun u => w u j)).comp (measurable_pi_apply i)
    | inr j =>
      apply Measurable.mul
      · exact ma.comp (measurable_pi_apply i)
      · exact ((featureMeasurable groups (fun u => w u j)).comp (measurable_pi_apply i))
  have mA (i) : Measurable (fun (d : ℕ → S) => a (d i)) := ma.comp (measurable_pi_apply i)
  have mY (i) : Measurable (fun (d : ℕ → S) => y (d i)) := my.comp (measurable_pi_apply i)
  have cs : Continuous sigmoid := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_sigmoid t).continuousAt
  obtain ⟨β,mβ,hβ⟩ := measurableRegression n Z
    (fun d i => logLoss (a (d i))) (fun d i t => sigmoid t - a (d i))
    (fun _ _ => logLossNonneg (binary _)) (fun _ _ => logLossStep _)
    (fun _ _ => cs.sub continuous_const) (by
      intro b j
      unfold gradient scoreMean predictor
      have ms := cs.measurable
      fun_prop) ε pos
  obtain ⟨b,mb,hb⟩ := measurableRegression n W
    (fun d i t => (t - y (d i))^2 / 2) (fun d i t => t - y (d i))
    (fun _ _ _ => by positivity) (fun _ _ _ h => by nlinarith [sq_nonneg h])
    (fun _ _ => continuous_id.sub continuous_const) (by
      intro b j
      unfold gradient scoreMean predictor
      fun_prop) ε pos
  refine ⟨β,fun d => b d ∘ Sum.inl,fun d => b d ∘ Sum.inr,mβ,
    Measurable.of_eval (fun j => by simp only [Function.comp_apply]; fun_prop),
    Measurable.of_eval (fun j => by simp only [Function.comp_apply]; fun_prop),fun d => ?_⟩
  constructor
  · exact fun j => (hβ d j).le
  · intro j
    simpa only [outcomeScore,gradient,Function.comp_apply,one_mul,predictor,W,Fintype.sum_sum_type,Finset.mul_sum,mul_left_comm,
      interactionDesign,Sum.elim_inr,Sum.elim_inl] using (hb d (.inl j)).le
  · intro j
    simpa only [outcomeScore,gradient,Function.comp_apply,predictor,W,Fintype.sum_sum_type,Finset.mul_sum,mul_left_comm,
      interactionDesign,Sum.elim_inl,Sum.elim_inr] using (hb d (.inr j)).le

/-- A rule returns three coefficient vectors. For positive n each
average feature score is at most 1/sqrt(n) in absolute value. -/
structure CheckedRule (x : S → I) (a y : S → ℝ) (z : I → J → ℝ) (w : I → L → ℝ) where
  β : ℕ → (ℕ → S) → J → ℝ
  base : ℕ → (ℕ → S) → L → ℝ
  shift : ℕ → (ℕ → S) → L → ℝ
  measurable : ∀ n, Measurable (β n) ∧ Measurable (base n) ∧ Measurable (shift n)
  sample : ∀ n d e, (∀ i < n, d i = e i) →
    β n d = β n e ∧ base n d = base n e ∧ shift n d = shift n e
  check : ∀ n, 0 < n → ∀ d, WithinTolerance (x ∘ d) (a ∘ d) (y ∘ d) n z w
    (β n d) (base n d) (shift n d) (1 / sqrt n)

omit [MeasurableSpace S] [Fintype I] [DecidableEq I] in
theorem WithinTolerance.congr {z : I → J → ℝ} {w : I → L → ℝ} {n : ℕ}
    {b : J → ℝ} {c d : L → ℝ} {ε : ℝ} {r s : ℕ → S}
    (ok : WithinTolerance (x ∘ r) (a ∘ r) (y ∘ r) n z w b c d ε)
    (agree : ∀ i < n, r i = s i) :
    WithinTolerance (x ∘ s) (a ∘ s) (y ∘ s) n z w b c d ε := by
  have eq (f : S → ℝ) :
      scoreMean n (fun i => f (s i)) = scoreMean n (fun i => f (r i)) := by
    unfold scoreMean
    congr 1
    exact Finset.sum_congr rfl (fun i hi => congrArg f (agree i (Finset.mem_range.mp hi)).symm)
  constructor
  · intro j
    simp only [logitScore,Function.comp_apply]
    rw [eq (fun t => z (x t) j * (prob z b (x t) - a t))]
    exact ok.logit j
  · intro j
    simp only [outcomeScore,Function.comp_apply]
    rw [eq (fun t => 1 * w (x t) j * (predictor w c (x t) + a t * predictor w d (x t) - y t))]
    exact ok.main j
  · intro j
    simp only [outcomeScore,Function.comp_apply]
    rw [eq (fun t => a t * w (x t) j * (predictor w c (x t) + a t * predictor w d (x t) - y t))]
    exact ok.interaction j

theorem checkedRuleExists (groups : ∀ u, MeasurableSet {r | x r = u})
    (binary : ∀ r, a r = 0 ∨ a r = 1) (ma : Measurable a) (my : Measurable y)
    (z : I → J → ℝ) (w : I → L → ℝ) :
    Nonempty (CheckedRule x a y z w) := by
  let tol := fun n : ℕ => if n = 0 then (1 : ℝ) else 1 / sqrt n
  have pos (n) : 0 < tol n := by
    unfold tol
    split
    · exact one_pos
    · rename_i h
      have hn := Nat.pos_of_ne_zero h
      positivity
  choose b c d mb mc md ok using fun n => measurableFits groups binary ma my z w n (tol n) (pos n)
  let take := fun (n : ℕ) (r : ℕ → S) i => r (if i < n then i else 0)
  have mt (n) : Measurable (take n) := Measurable.of_eval (fun _ => measurable_pi_apply _)
  refine ⟨⟨fun n => if n = 0 then 0 else b n ∘ take n,
    fun n => if n = 0 then 0 else c n ∘ take n,fun n => if n = 0 then 0 else d n ∘ take n,
    ?_,?_,?_⟩⟩
  · intro n
    by_cases h : n = 0
    · simp only [ite_eq_left h]
      exact ⟨measurable_const,measurable_const,measurable_const⟩
    · simp only [ite_eq_right h]
      exact ⟨(mb n).comp (mt n),(mc n).comp (mt n),(md n).comp (mt n)⟩
  · intro n r s agree
    by_cases h : n = 0
    · simp [h]
    have he : take n r = take n s := by
      funext i
      apply agree
      split
      · assumption
      · exact Nat.pos_of_ne_zero h
    simp [h,he]
  · intro n hn r
    have fit := ok n (take n r)
    simp only [tol,ite_eq_right hn.ne'] at fit ⊢
    exact fit.congr (fun i hi => by simp [take,hi])

end
end CausalEconometrics.ProfileInference
