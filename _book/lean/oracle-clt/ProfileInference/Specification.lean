import ProfileInference.Regression

open Filter
open scoped Topology
namespace CausalEconometrics.Regression
open ProfileInference ProfileInference.Quantile
noncomputable section

variable {I H J K : Type*} [Fintype I] [Fintype H] [DecidableEq H] [Fintype J] [Fintype K]
    {f : I → H} {a p y : I → ℝ} {L : ℝ} {x : H → K → ℝ} {z : H → J → ℝ}
    {e : I → (I → ℝ) → ℝ}

theorem regroup (f : I → H) (a p : I → ℝ) (v : H → I → ℝ) :
    ∑ i, p i * a i * v (f i) i =
    ∑ u, ∑ i, p i * Bootstrap.selected f a u i * v u i := by
  rw [Finset.sum_comm (s := Finset.univ (α := H))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)]
  · simp [Bootstrap.selected,Bootstrap.group]
  · intro u _ ne
    simp [Bootstrap.selected,Bootstrap.group,Ne.symm ne]

omit [Fintype H] in
theorem controlShare (f : I → H) (a p : I → ℝ) (u : H)
    (pos : 0 < Bootstrap.total (Bootstrap.group f u) p) :
    Bootstrap.propensity f (1-a) u p = 1-Bootstrap.propensity f a u p := by
  have eq : Bootstrap.total (Bootstrap.selected f (1-a) u) p =
      Bootstrap.total (Bootstrap.group f u) p - Bootstrap.total (Bootstrap.selected f a u) p := by
    simp only [Bootstrap.total,Bootstrap.selected,Pi.sub_apply,Pi.one_apply,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Bootstrap.propensity,Bootstrap.propensity,eq,sub_div,div_self pos.ne']

/-- If the logistic family contains every true profile share, its
population score vanishes at those coefficients. -/
theorem trueScore {d : J → ℝ} (truth : ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (mass : ∀ u, 0 < Bootstrap.total (Bootstrap.group f u) p) :
    score (z ∘ f) a (p,d) = 0 := by
  have eq (i) : prob (z ∘ f) d i = prob z d (f i) := rfl
  funext j
  simp only [score,columns,Function.comp_apply,Pi.zero_apply,eq]
  have aux (i) : z (f i) j * (p i * (prob z d (f i) - a i)) =
      p i * (1:I → ℝ) i * (z (f i) j * (prob z d (f i) - a i)) := by simp; ring
  simp_rw [aux]
  rw [regroup f 1 p (fun u i => z u j * (prob z d u - a i))]
  refine Finset.sum_eq_zero fun u _ => ?_
  have single (i) : p i * Bootstrap.selected f 1 u i * (z u j * (prob z d u - a i)) =
      z u j * (prob z d u * (p i * Bootstrap.group f u i) -
        p i * Bootstrap.selected f a u i) := by simp [Bootstrap.selected]; ring
  simp_rw [single]
  have hmass := (mass u).ne'
  unfold Bootstrap.total at hmass
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,truth,Bootstrap.propensity,
    Bootstrap.total,Bootstrap.total,div_mul_cancel₀ _ hmass,sub_self,mul_zero]

theorem Design.correct (h : Design (z ∘ f) a p)
    {d : J → ℝ} (truth : ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (mass : ∀ u, 0 < Bootstrap.total (Bootstrap.group f u) p) (i : I) :
    fittedProb (z ∘ f) a i p = Bootstrap.propensity f a (f i) p := by
  rw [fittedProb,logitEq h.positive h.rank (trueScore truth mass)]
  exact truth (f i)

theorem groupedObjective {share : H → ℝ} (truth : ∀ i, e i p = share (f i))
    (x : H → K → ℝ) (y : I → ℝ) (τ : ℝ) (b : K → ℝ) :
    objective (x ∘ f) y τ (weights e a p) b =
      ∑ u, odds (share u) *
        Bootstrap.cost (Bootstrap.selected f a u) y τ (predictor x b u) p := by
  let v := fun u i => odds (share u) * loss τ (y i) (predictor x b u)
  have eq : objective (x ∘ f) y τ (weights e a p) b = ∑ i, p i * a i * v (f i) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [weights,truth,mul_assoc]
    rfl
  rw [eq,regroup]
  apply Finset.sum_congr rfl
  intro u _
  rw [Bootstrap.cost,Bootstrap.total,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold v; ring

/-- A single coefficient vector realizes a conditional quantile in
every profile. At sensitivity one, this restriction drops out. -/
def Specified (f : I → H) (x : H → K → ℝ) (a y : I → ℝ) (L : ℝ) (p : I → ℝ) :=
  L = 1 ∨ ∃ b, ∀ u, ∃ k, predictor x b u = y k ∧
    Bootstrap.Jump (Bootstrap.selected f a u) y (level L) (y k) p

variable [Nonempty I]

theorem armAgreement (truth : ∀ i, e i p = Bootstrap.propensity f a (f i) p)
    (law : Bootstrap.Regular f a y L p) (fit : Specified f x a y L p) :
    armValue e (x ∘ f) a y L p = Bootstrap.arm f a y L p := by
  have den : denom e a p = ∑ u, Bootstrap.total (Bootstrap.selected f a u) p /
      Bootstrap.propensity f a u p := by
    unfold denom
    simp_rw [truth,div_eq_mul_inv]
    rw [regroup f a p (fun u _ => (Bootstrap.propensity f a u p)⁻¹)]
    simp only [Bootstrap.total,Finset.sum_mul]
  have nom : base e a y p = ∑ u, Bootstrap.total (fun i => Bootstrap.selected f a u i * y i) p /
      Bootstrap.propensity f a u p := by
    unfold base
    simp_rw [truth]
    rw [regroup f a p (fun u i => y i / Bootstrap.propensity f a u p)]
    simp only [Bootstrap.total,Finset.sum_div,mul_div_assoc,mul_assoc]
  rw [armValue,Bootstrap.arm,den,nom]
  congr 1
  simp only [Bootstrap.contribution,Finset.sum_add_distrib]
  congr 1
  rcases fit with eq|⟨b,ok⟩
  · simp [eq]
  have best (u) :
      Bootstrap.best (Bootstrap.selected f a u) y (level L) p =
        Bootstrap.cost (Bootstrap.selected f a u) y (level L) (predictor x b u) p := by
    obtain ⟨k,eq,hk⟩ := ok u
    rw [eq,hk.stable.eq_of_nhds]
  have opt (c) : objective (x ∘ f) y (level L) (weights e a p) b ≤
      objective (x ∘ f) y (level L) (weights e a p) c := by
    rw [groupedObjective (share := fun u => Bootstrap.propensity f a u p) truth,groupedObjective (share := fun u => Bootstrap.propensity f a u p) truth]
    apply Finset.sum_le_sum
    intro u _
    have le : 0 ≤ odds (Bootstrap.propensity f a u p) := by
      have bound : Bootstrap.propensity f a u p < 1 :=
        (div_lt_one ((law.overlap u).1.trans (law.overlap u).2)).mpr (law.overlap u).2
      exact div_nonneg (sub_nonneg.mpr bound.le) (law.positive u).le
    apply mul_le_mul_of_nonneg_left _ le
    obtain ⟨k,eq,hk⟩ := ok u
    rw [eq]
    by_cases same : predictor x c u = y k
    · rw [same]
    · exact (hk.minimum same).le
  rw [minimum,attained opt,groupedObjective (share := fun u => Bootstrap.propensity f a u p) truth,Finset.mul_sum]
  simp only [best,mul_assoc]

omit [Nonempty I] [Fintype H] in
theorem Specified.crossing (fit : Specified f x a y L p) :
    L = 1 ∨ ∀ u, ∃ k, Bootstrap.Jump (Bootstrap.selected f a u) y (level L) (y k) p := by
  rcases fit with eq|⟨b,h⟩
  · exact .inl eq
  right
  intro u
  obtain ⟨k,_,hk⟩ := h u
  exact ⟨k,hk⟩

/-- The shared-coefficient population endpoint agrees with the
profile-by-profile bound under correct specification of both models.
Apply also with the negated outcome for the other endpoint. -/
theorem endpointAgreement (design : Design (z ∘ f) a p) (hL : 1 ≤ L)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      Bootstrap.total (Bootstrap.selected f a u) p < Bootstrap.total (Bootstrap.group f u) p)
    {d : J → ℝ} (truth : ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (tr : Specified f x a y L p) (co : Specified f x (1-a) (-y) L p) :
    endpoint (z ∘ f) (x ∘ f) a y L p = Bootstrap.endpoint f a y L p := by
  have mass (u) := (overlap u).1.trans (overlap u).2
  have eq := design.correct truth mass
  have ce (i) : control (z ∘ f) a i p = Bootstrap.propensity f (1-a) (f i) p := by
    rw [control,eq,controlShare _ _ _ _ (mass _)]
  have tc : Bootstrap.Regular f a y L p := ⟨hL,design.binary,overlap,tr.crossing⟩
  have cc : Bootstrap.Regular f (1-a) (-y) L p := by
    refine ⟨hL,design.second.binary,?_,co.crossing⟩
    intro u
    have m : Bootstrap.total (Bootstrap.selected f (1-a) u) p =
        Bootstrap.total (Bootstrap.group f u) p - Bootstrap.total (Bootstrap.selected f a u) p := by
      simp only [Bootstrap.total,Bootstrap.selected,Pi.sub_apply,Pi.one_apply,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [m]
    exact ⟨sub_pos.mpr (overlap u).2,sub_lt_self _ (overlap u).1⟩
  exact congrArg₂ (· + ·) (armAgreement eq tc tr) (armAgreement ce cc co)

omit [Nonempty I] [Fintype H] in
theorem jumpPersists {u : H} {q τ : ℝ}
    (jump : Bootstrap.Jump (Bootstrap.selected f a u) y τ q p)
    (pos : ∀ i, 0 < p i) (bin : ∀ i, a i = 0 ∨ a i = 1) :
    ∀ᶠ r in 𝓝 p, Bootstrap.Jump (Bootstrap.selected f a u) y τ q r := by
  let w := Bootstrap.selected f a u
  have m (v : I → ℝ) := (Bootstrap.totalSmooth v p).continuousAt.tendsto
  have center := (m w).const_mul τ
  have left := (m (fun i => w i * below (y i) q)).eventually_lt center jump.left
  have right := center.eventually_lt (m (fun i => w i * through (y i) q)) jump.right
  have all : ∀ᶠ r in 𝓝 p, ∀ i, 0 < r i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (pos i))
  filter_upwards [left,right,all] with r l h hr
  refine ⟨fun i => mul_nonneg (hr i).le ?_,l,h⟩
  rcases bin i with ha|ha <;> by_cases hh : f i = u <;>
    simp [Bootstrap.selected,Bootstrap.group,ha,hh]

omit [Nonempty I] in
theorem Specified.smooth (fit : Specified f x a y L p) (arm : ArmLaw e a p)
    (shares : ∀ r : I → ℝ, ∃ s : H → ℝ, (∀ i, e i r = s (f i)) ∧ ∀ u, 0 ≤ odds (s u)) :
    ContDiffAt ℝ 1 (armValue e (x ∘ f) a y L) p := by
  apply arm.ofSmoothLoss
  rcases fit with eq|⟨b,ok⟩
  · simp only [eq,div_one,sub_self,zero_mul]
    exact contDiffAt_const
  choose k hk jump using ok
  have all := eventually_all.mpr (fun u => jumpPersists (jump u) arm.positive arm.binary)
  have sm : ContDiffAt ℝ 1 (fun r => objective (x ∘ f) y (level L) (weights e a r) b) p :=
    ContDiffAt.sum fun i _ => (arm.weightSmooth i).mul contDiffAt_const
  apply (contDiffAt_const (c := L-1/L) |>.mul sm).congr_of_eventuallyEq
  filter_upwards [all] with r hr
  obtain ⟨s,hs,nn⟩ := shares r
  apply congrArg ((L-1/L) * ·)
  apply attained
  intro c
  rw [groupedObjective hs,groupedObjective hs]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (nn u)
  rw [hk]
  by_cases eq : predictor x c u = y (k u)
  · rw [eq]
  · exact ((hr u).minimum eq).le

omit [Nonempty I] in
theorem specifiedSmooth (design : Design (z ∘ f) a p)
    (tr : Specified f x a y L p) (co : Specified f x (1-a) (-y) L p) :
    ContDiffAt ℝ 1 (endpoint (z ∘ f) (x ∘ f) a y L) p := by
  have pos (d : J → ℝ) (u) : 0 < prob z d u := Real.sigmoid_pos _
  have less (d : J → ℝ) (u) : prob z d u < 1 := Real.sigmoid_lt_one _
  apply ContDiffAt.add (tr.smooth design.first ?_) (co.smooth design.second ?_)
  · intro r
    let d := logit (z ∘ f) a r
    exact ⟨prob z d,fun _ => rfl,fun u => div_nonneg (sub_nonneg.mpr (less d u).le) (pos d u).le⟩
  · intro r
    let d := logit (z ∘ f) a r
    exact ⟨fun u => 1-prob z d u,fun _ => rfl,fun u =>
      div_nonneg (sub_nonneg.mpr (sub_le_self _ (pos d u).le)) (sub_nonneg.mpr (less d u).le)⟩

end
end CausalEconometrics.Regression
