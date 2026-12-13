import ProfileInference.QuantileTies

open MeasureTheory Filter
namespace CausalEconometrics.ProfileInference.Quantile
noncomputable section

def factor (L e : ℝ) := (L-1/L)*odds e
def low (L e : ℝ) := 1 + odds e / L
def high (L e : ℝ) := 1 + L * odds e

theorem factorEdges {L e : ℝ} (hL : 1 ≤ L) (he : e ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ factor L e ∧
    1/e - factor L e * (-level L) = high L e ∧
    1/e - factor L e * (1-level L) = low L e := by
  have hl : 0 < L := by linarith
  have hp := he.1
  have ord := div_pos (sub_pos.mpr he.2) hp
  have h : 1/L ≤ L := (div_le_self zero_le_one hL).trans hL
  refine ⟨mul_nonneg (sub_nonneg.mpr h) ord.le,?_,?_⟩ <;>
    unfold factor level odds <;> first | unfold low | unfold high
  all_goals unfold odds; field_simp; ring

theorem extremalWeight {L e y q g : ℝ} (hL : 1 ≤ L) (he : e ∈ Set.Ioo (0:ℝ) 1)
    (s : Slope (level L) y q g) :
    let W := 1/e - factor L e * g
    W ∈ Set.Icc (low L e) (high L e) ∧
      W*y = y/e + factor L e * loss (level L) y q + q * (W - 1/e) := by
  obtain ⟨pos,hi,lo⟩ := factorEdges hL he
  intro W
  constructor
  · rw [← lo,← hi]
    exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left s.2.1 pos) _,
      sub_le_sub_left (mul_le_mul_of_nonneg_left s.1 pos) _⟩
  · have eq : loss (level L) y q = g * (q-y) := by
      unfold loss
      rcases lt_trichotomy y q with lt|rfl|gt
      · rw [s.2.2.1 lt,max_eq_right (sub_nonneg.mpr lt.le)]
        ring
      · simp
      · rw [s.2.2.2 gt,max_eq_left (sub_nonpos.mpr gt.le)]
        ring
    rw [eq]
    unfold W
    ring

theorem admissibleBound {L e W : ℝ} (hL : 1 ≤ L) (he : e ∈ Set.Ioo (0:ℝ) 1)
    (box : W ∈ Set.Icc (low L e) (high L e)) (y q : ℝ) :
    W*y ≤ y/e + factor L e * loss (level L) y q + q * (W - 1/e) := by
  obtain ⟨_,hi,lo⟩ := factorEdges hL he
  unfold loss
  rcases le_total q y with h|h
  · have up := mul_le_mul_of_nonneg_right (box.2.trans hi.ge) (sub_nonneg.mpr h)
    rw [max_eq_left (sub_nonpos.mpr h)]
    simp only [div_eq_mul_inv] at up ⊢
    linarith
  · have dn := mul_le_mul_of_nonpos_right (lo.le.trans box.1) (sub_nonpos.mpr h)
    rw [max_eq_right (sub_nonneg.mpr h)]
    simp only [div_eq_mul_inv] at dn ⊢
    linarith

variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DecidableEq I]

/-- Within each profile the total weighted arm mass equals its
population mass. The weight function is indexed by the profile. -/
structure Admissible (P : Measure Ω) (Z : Ω → S) (x : S → I) (a : S → ℝ)
    (p : I → ℝ) (L : ℝ) (W : I → S → ℝ) : Prop where
  measurable : ∀ u, Measurable (W u)
  box : ∀ u r, W u r ∈ Set.Icc (low L (p u)) (high L (p u))
  calibrated : ∀ u, pop P Z x (fun r => a r * W u r) u = pop P Z x (fun _ => 1) u

def weighted [Fintype I] (P : Measure Ω) (Z : Ω → S) (x : S → I) (a y : S → ℝ)
    (W : I → S → ℝ) :=
  ∑ u, pop P Z x (fun r => a r * (W u r * y r)) u

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S}
    {x : S → I} {a y : S → ℝ} {p q : I → ℝ} {L : ℝ} {W : I → S → ℝ}

theorem Admissible.integrable (ok : Admissible P Z x a p L W) (mz : AEMeasurable Z P) (u : I) :
    Integrable (W u ∘ Z) P ∧ (∀ᵐ ω ∂P, ‖W u (Z ω)‖ ≤ |low L (p u)| + |high L (p u)|) := by
  have bound : ∀ᵐ ω ∂P, ‖W u (Z ω)‖ ≤ |low L (p u)| + |high L (p u)| := by
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨lo,hi⟩ := ok.box u (Z ω)
    constructor <;> linarith [neg_le_abs (low L (p u)),le_abs_self (high L (p u)),
      abs_nonneg (low L (p u)),abs_nonneg (high L (p u))]
  exact ⟨Integrable.of_bound ((ok.measurable u).comp_aemeasurable mz).aestronglyMeasurable
    _ bound,bound⟩

def dual (x : S → I) (a y : S → ℝ) (p q : I → ℝ) (L : ℝ) (W : I → S → ℝ) (u : I) (r : S) :=
  (p u)⁻¹ * mark x u (fun s => a s * y s) r +
    factor L (p u) * mark x u (fun s => a s * loss (level L) (y s) (q u)) r +
    q u * (mark x u (fun s => a s * W u s) r - (p u)⁻¹ * mark x u a r)

theorem Admissible.dualIntegral (ok : Admissible P Z x a p L W) (law : Design P Z x a y p)
    (mz : AEMeasurable Z P) (pos : ∀ u, 0 < p u) (q : I → ℝ) (u : I) :
    Integrable (fun ω => dual x a y p q L W u (Z ω)) P ∧
    (∫ ω, dual x a y p q L W u (Z ω) ∂P) =
      pop P Z x (fun r => a r * y r) u / p u +
        factor L (p u) * pop P Z x (fun r => a r * loss (level L) (y r) (q u)) u := by
  have ia := markedMoment mz law.groups u law.assign (Integrable.of_bound
    (law.assign.comp_aemeasurable mz).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rcases law.binary (Z ω) with h|h <;> simp [h]))
  have iw := markedMoment mz law.groups u (v := fun r => a r * W u r) (law.assign.mul (ok.measurable u))
    (law.armMoment mz (ok.integrable mz u).1)
  have iy := markedMoment mz law.groups u (v := fun r => a r * y r) (law.assign.mul law.outcome) (law.armMoment mz law.moment)
  have il := markedMoment mz law.groups u (v := fun s => a s * loss (level L) (y s) (q u))
    (by have ha := law.assign; have hy := law.outcome; unfold loss; fun_prop)
    (law.lossMoment mz _ _)
  have ib := (iy.const_mul (p u)⁻¹).add (il.const_mul (factor L (p u)))
  have ic := (iw.sub (ia.const_mul (p u)⁻¹)).const_mul (q u)
  refine ⟨ib.add ic,?_⟩
  unfold dual
  rw [integral_add (f := fun ω => (p u)⁻¹ * mark x u (fun r => a r*y r) (Z ω) +
    factor L (p u) * mark x u (fun s => a s * loss (level L) (y s) (q u)) (Z ω))
    (g := fun ω => q u * (mark x u (fun r => a r * W u r) (Z ω) -
      (p u)⁻¹ * mark x u a (Z ω))) ib ic,integral_add (iy.const_mul _) (il.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub iw (ia.const_mul _),integral_const_mul]
  have eq : pop P Z x (fun r => a r * W u r) u - (p u)⁻¹ * pop P Z x a u = 0 := by
    rw [ok.calibrated,law.balance,inv_mul_eq_div,mul_div_cancel_right₀ _ (pos u).ne',sub_self]
  unfold pop at eq ⊢
  rw [eq,mul_zero,add_zero,inv_mul_eq_div]

variable [Fintype I]

theorem Admissible.dualTotal (ok : Admissible P Z x a p L W) (law : Design P Z x a y p)
    (mz : AEMeasurable Z P) (pos : ∀ u, 0 < p u) (q : I → ℝ) :
    (∑ u, ∫ ω, dual x a y p q L W u (Z ω) ∂P) = target P Z x a y p q L := by
  unfold target popBase popRisk
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [(ok.dualIntegral law mz pos q u).2,factor,mul_assoc]

/-- Every calibrated weight obeys the upper bound at any benchmark,
even a misspecified conditional quantile. -/
theorem Admissible.bound (ok : Admissible P Z x a p L W) (law : Design P Z x a y p)
    (mz : AEMeasurable Z P) (inside : ∀ u, p u ∈ Set.Ioo (0:ℝ) 1) (hL : 1 ≤ L) (q : I → ℝ) :
    weighted P Z x a y W ≤ target P Z x a y p q L := by
  rw [← ok.dualTotal law mz (fun u => (inside u).1)]
  apply Finset.sum_le_sum
  intro u _
  have mw := ok.measurable u
  have iw : Integrable ((fun r => W u r * y r) ∘ Z) P :=
    law.moment.bdd_mul (mw.comp_aemeasurable mz).aestronglyMeasurable (ok.integrable mz u).2
  apply integral_mono (markedMoment mz law.groups u (law.assign.mul (mw.mul law.outcome))
    (law.armMoment mz iw)) (ok.dualIntegral law mz (fun u => (inside u).1) q u).1
  intro ω
  have h := admissibleBound hL (inside u) (ok.box u (Z ω)) (y (Z ω)) (q u)
  by_cases he : x (Z ω) = u
  · rcases law.binary (Z ω) with ha|ha
    · simp [mark,dual,he,ha]
    · simpa only [Pi.mul_apply,dual,mark,he,ite_true,ha,one_mul,mul_one,one_div,inv_mul_eq_div] using h
  · simp [dual,mark,he]

/-- Transform a centered quantile slope into a calibrated inverse
weight. Interior weights are allowed at a tie. -/
theorem attain (law : Design P Z x a y p) (mz : AEMeasurable Z P)
    (inside : ∀ u, p u ∈ Set.Ioo (0:ℝ) 1) (hL : 1 ≤ L) (g : S → ℝ)
    (mg : Measurable g) (hs : ∀ r, Slope (level L) (y r) (q (x r)) (g r))
    (center : ∀ u, pop P Z x (fun r => a r * g r) u = 0) :
    ∃ W, Admissible P Z x a p L W ∧ weighted P Z x a y W = target P Z x a y p q L := by
  let V := fun u r => 1 / p u - factor L (p u) * g r
  have ok : Admissible P Z x a p L V := by
    refine ⟨fun u => measurable_const.sub (measurable_const.mul mg),fun u r => ?_,fun u => ?_⟩
    · obtain ⟨pos,hi,lo⟩ := factorEdges hL (inside u)
      rw [← hi,← lo]
      exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (hs r).2.1 pos) _,
        sub_le_sub_left (mul_le_mul_of_nonneg_left (hs r).1 pos) _⟩
    · have ia := markedMoment mz law.groups u law.assign (Integrable.of_bound
        (law.assign.comp_aemeasurable mz).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
          rcases law.binary (Z ω) with h|h <;> simp [h]))
      have ig := markedMoment mz law.groups u (v := fun r => a r * g r) (law.assign.mul mg)
        (law.slopeMoment mz mg hs)
      have eq (r) : mark x u (fun s => a s * V u s) r =
          (p u)⁻¹ * mark x u a r - factor L (p u) * mark x u (fun s => a s * g s) r := by
        by_cases h : x r = u <;> simp [mark,h,V]; ring
      have e : pop P Z x (fun s => a s * V u s) u = (p u)⁻¹ * pop P Z x a u -
          factor L (p u) * pop P Z x (fun r => a r * g r) u := by
        unfold pop
        simp_rw [eq]
        rw [integral_sub (ia.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul]
      rw [e,center u,mul_zero,sub_zero,law.balance,inv_mul_eq_div,
        mul_div_cancel_right₀ _ (inside u).1.ne']
  refine ⟨V,ok,?_⟩
  rw [← ok.dualTotal law mz (fun u => (inside u).1)]
  apply Finset.sum_congr rfl
  intro u _
  apply integral_congr_ae
  filter_upwards with ω
  by_cases he : x (Z ω) = u
  · have slope := hs (Z ω)
    rw [he] at slope
    have eq := (extremalWeight hL (inside u) slope).2
    rcases law.binary (Z ω) with ha|ha
    · simp [dual,mark,he,ha]
    · simpa only [V,dual,mark,he,ite_true,ha,one_mul,mul_one,one_div,inv_mul_eq_div] using eq
  · simp [dual,mark,he]

/-- Sharpness over the class of calibrated weights in Chapter 5.
The maximum is attained, also for sensitivity one. -/
theorem Conditional.sharp (truth : Conditional P Z x a y (level L) q)
    (law : Design P Z x a y p) (mz : AEMeasurable Z P)
    (inside : ∀ u, p u ∈ Set.Ioo (0:ℝ) 1) (hL : 1 ≤ L) :
    IsGreatest {v | ∃ W, Admissible P Z x a p L W ∧ weighted P Z x a y W = v}
      (target P Z x a y p q L) := by
  obtain ⟨g,mg,hs,center⟩ := truth.centered law mz
  refine ⟨attain law mz inside hL g mg hs center,?_⟩
  rintro _ ⟨W,ok,rfl⟩
  exact ok.bound law mz inside hL q

end
end CausalEconometrics.ProfileInference.Quantile
