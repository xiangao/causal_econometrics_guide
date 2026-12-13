import ProfileInference.QuantileWeights

namespace CausalEconometrics.ProfileInference.Quantile
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A product coupling for marginal masses that need not sum to one.
Both marginals are zero when their common total is zero. -/
theorem couple (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (equal : ∑ i, a i = ∑ j, b j) :
    ∃ M : I → J → ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = a i) ∧
      (∀ j, ∑ i, M i j = b j) := by
  have nonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ha i)
  rcases nonneg.eq_or_lt with zero|pos
  · have za := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp zero.symm
    have zb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp (zero.trans equal).symm
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun i => by simp [za i (Finset.mem_univ _)],
      fun j => by simp [zb j (Finset.mem_univ _)]⟩
  · refine ⟨fun i j => a i * b j / ∑ k, a k,fun i j =>
      div_nonneg (mul_nonneg (ha i) (hb j)) pos.le,fun i => ?_,fun j => ?_⟩
    · rw [← Finset.sum_div,← Finset.mul_sum,← equal,mul_div_cancel_right₀ _ pos.ne']
    · rw [← Finset.sum_div,← Finset.sum_mul,mul_div_cancel_left₀ _ pos.ne']

/-- Matrices of treated and control masses indexed by (Y₁,Y₀). Row
and column totals specify all four arm-specific marginals. -/
structure Tables (A B : I → ℝ) (C D : J → ℝ) (l h : ℝ) (T U : I → J → ℝ) : Prop where
  treated : ∀ i j, 0 ≤ T i j
  control : ∀ i j, 0 ≤ U i j
  odds : ∀ i j, l*T i j ≤ U i j ∧ U i j ≤ h*T i j
  tr : ∀ i, ∑ j, T i j = A i
  cr : ∀ i, ∑ j, U i j = B i
  tc : ∀ j, ∑ i, T i j = C j
  cc : ∀ j, ∑ i, U i j = D j

/-- Couple separately at the two endpoints of the allowed odds
interval. This preserves both arms' marginal specifications. -/
theorem coupleOdds (A B : I → ℝ) (C D : J → ℝ) (l h : ℝ)
    (pos : 0 < l) (order : l ≤ h)
    (a : ∀ i, 0 ≤ A i) (c : ∀ j, 0 ≤ C j)
    (rows : ∀ i, l*A i ≤ B i ∧ B i ≤ h*A i)
    (cols : ∀ j, l*C j ≤ D j ∧ D j ≤ h*C j)
    (eq : ∑ i, A i = ∑ j, C j) (eq' : ∑ i, B i = ∑ j, D j) :
    ∃ T U, Tables A B C D l h T U := by
  rcases order.eq_or_lt with same|lt
  · subst h
    obtain ⟨M,hm,hr,hc⟩ := couple A C a c eq
    refine ⟨M,fun i j => l*M i j,hm,fun i j => mul_nonneg pos.le (hm i j),
      fun _ _ => ⟨le_rfl,le_rfl⟩,hr,fun i => ?_,hc,fun j => ?_⟩
    · rw [← Finset.mul_sum,hr]
      exact le_antisymm (rows i).1 (rows i).2
    · rw [← Finset.mul_sum,hc]
      exact le_antisymm (cols j).1 (cols j).2
  let highPart := fun x y : ℝ => (y-l*x)/(h-l)
  let lowPart := fun x y : ℝ => x - highPart x y
  have highPos {x y} (ok : l*x ≤ y ∧ y ≤ h*x) : 0 ≤ highPart x y :=
    div_nonneg (sub_nonneg.mpr ok.1) (sub_nonneg.mpr lt.le)
  have lowPos {x y} (ok : l*x ≤ y ∧ y ≤ h*x) : 0 ≤ lowPart x y :=
    sub_nonneg.mpr ((div_le_iff₀ (sub_pos.mpr lt)).mpr (by linarith [ok.2]))
  have recover (x y) : l*lowPart x y + h*highPart x y = y := by
    unfold lowPart highPart
    have ne := (sub_pos.mpr lt).ne'
    field_simp
    ring
  have eqHi : ∑ i, highPart (A i) (B i) = ∑ j, highPart (C j) (D j) := by
    simp only [highPart,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,eq,eq']
  have eqLo : ∑ i, lowPart (A i) (B i) = ∑ j, lowPart (C j) (D j) := by
    simp only [lowPart,Finset.sum_sub_distrib,eq,eqHi]
  obtain ⟨H,ph,rh,ch⟩ := couple _ _ (fun i => highPos (rows i)) (fun j => highPos (cols j)) eqHi
  obtain ⟨M,pm,rm,cm⟩ := couple _ _ (fun i => lowPos (rows i)) (fun j => lowPos (cols j)) eqLo
  refine ⟨fun i j => M i j + H i j,fun i j => l*M i j + h*H i j,
    fun i j => add_nonneg (pm i j) (ph i j),
    fun i j => add_nonneg (mul_nonneg pos.le (pm i j)) (mul_nonneg (pos.trans lt).le (ph i j)),
    fun i j => ?_,fun i => ?_,fun i => ?_,fun j => ?_,fun j => ?_⟩
  · constructor <;> nlinarith [pm i j,ph i j]
  · rw [Finset.sum_add_distrib,rm,rh]; exact sub_add_cancel _ _
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,rm,rh,recover]
  · rw [Finset.sum_add_distrib,cm,ch]; exact sub_add_cancel _ _
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,cm,ch,recover]

/-- The joint law within a profile reproduces the observed arm tables
and the two reweighted potential-outcome distributions. Its conditional
assignment odds satisfy the chapter's marginal sensitivity model at
every point of positive mass. -/
structure JointLaw (A : I → ℝ) (D : J → ℝ) (w : I → ℝ) (v : J → ℝ) (p L : ℝ)
    (T U : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ T i j ∧ 0 ≤ U i j
  total : ∑ i, ∑ j, (T i j + U i j) = 1
  observed1 : ∀ i, ∑ j, T i j = A i
  observed0 : ∀ j, ∑ i, U i j = D j
  potential1 : ∀ i, ∑ j, (T i j + U i j) = A i*w i
  potential0 : ∀ j, ∑ i, (T i j + U i j) = D j*v j
  assignment : ∀ i j, 0 < T i j + U i j →
    let e := T i j / (T i j + U i j)
    e ∈ Set.Ioo (0:ℝ) 1 ∧ (e/(1-e))/(p/(1-p)) ∈ Set.Icc (1/L) L

theorem assignmentOdds {p L t u : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hL : 1 ≤ L)
    (ht : 0 ≤ t) (mass : 0 < t+u)
    (box : odds p/L*t ≤ u ∧ u ≤ L*odds p*t) :
    let e := t/(t+u)
    e ∈ Set.Ioo (0:ℝ) 1 ∧ (e/(1-e))/(p/(1-p)) ∈ Set.Icc (1/L) L := by
  have po := div_pos (sub_pos.mpr hp.2) hp.1
  have pl : 0 < L := by linarith
  have pt : 0 < t := by
    rcases ht.eq_or_lt with z|pos
    · exfalso; linarith [box.2,congrArg (L*odds p * ·) z]
    · exact pos
  have pu := lt_of_lt_of_le (mul_pos (div_pos po pl) pt) box.1
  have pos := hp.1
  have left := sub_pos.mpr hp.2
  let e := t/(t+u)
  have den : 1-e = u/(t+u) := by unfold e; field_simp; ring
  have eq : (e/(1-e))/(p/(1-p)) = odds p*t/u := by
    rw [den]
    unfold e odds
    field_simp
  change e ∈ _ ∧ _ ∈ _
  rw [eq]
  refine ⟨⟨div_pos pt mass,(div_lt_one mass).mpr (by linarith)⟩,?_,?_⟩
  · rw [div_le_div_iff₀ pl pu]
    linarith [box.2]
  · rw [div_le_iff₀ pu]
    have z := box.1
    rw [div_mul_eq_mul_div,div_le_iff₀ pl] at z
    linarith

theorem jointWeights (A : I → ℝ) (D : J → ℝ) (w : I → ℝ) (v : J → ℝ)
    (p L : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hL : 1 ≤ L)
    (ha : ∀ i, 0 ≤ A i) (hd : ∀ j, 0 ≤ D j)
    (ta : ∑ i, A i = p) (td : ∑ j, D j = 1-p)
    (bw : ∀ i, w i ∈ Set.Icc (low L p) (high L p))
    (bv : ∀ j, v j ∈ Set.Icc (low L (1-p)) (high L (1-p)))
    (cw : ∑ i, A i*w i = 1) (cv : ∑ j, D j*v j = 1) :
    ∃ T U, JointLaw A D w v p L T U := by
  let B := fun i => A i*w i - A i
  let C := fun j => D j*v j - D j
  have pl : 0 < L := by linarith
  have po : 0 < odds p := div_pos (sub_pos.mpr hp.2) hp.1
  have inv : odds (1-p) = (odds p)⁻¹ := by simp [odds]
  have ord : odds p/L ≤ L*odds p :=
    (div_le_self po.le hL).trans (le_mul_of_one_le_left po.le hL)
  have cpos (j) : 0 ≤ C j := by
    have h := (bv j).1
    rw [low,inv] at h
    apply sub_nonneg.mpr
    exact le_mul_of_one_le_right (hd j) (by linarith [div_pos (inv_pos.mpr po) pl])
  have rows (i) : odds p/L*A i ≤ B i ∧ B i ≤ L*odds p*A i := by
    obtain ⟨lo,hi⟩ := bw i
    unfold low at lo
    unfold high at hi
    unfold B
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo (ha i),mul_le_mul_of_nonneg_left hi (ha i)]
  have cols (j) : odds p/L*C j ≤ D j ∧ D j ≤ L*odds p*C j := by
    obtain ⟨lo,hi⟩ := bv j
    rw [low,inv] at lo
    rw [high,inv] at hi
    have l : 1 ≤ L*odds p*(v j-1) := by
      field_simp at lo
      linarith
    have h : odds p/L*(v j-1) ≤ 1 := by
      field_simp at hi ⊢
      linarith
    unfold C
    constructor <;> linarith [mul_le_mul_of_nonneg_left l (hd j),mul_le_mul_of_nonneg_left h (hd j)]
  obtain ⟨T,U,law⟩ := coupleOdds A B C D _ _ (div_pos po pl) ord ha cpos rows cols
    (by simp [C,Finset.sum_sub_distrib,cv,td,ta]) (by simp [B,Finset.sum_sub_distrib,cw,ta,td])
  have marginal (i) : ∑ j, (T i j + U i j) = A i*w i := by
    rw [Finset.sum_add_distrib,law.tr,law.cr]; unfold B; ring
  exact ⟨T,U,fun i j => ⟨law.treated i j,law.control i j⟩,by simp_rw [marginal]; exact cw,
    law.tr,law.cc,marginal,fun j => by
      rw [Finset.sum_add_distrib,law.tc,law.cc]; exact sub_add_cancel _ _,
    fun i j hm => assignmentOdds hp hL (law.treated i j) hm (law.odds i j)⟩

end
end CausalEconometrics.ProfileInference.Quantile
