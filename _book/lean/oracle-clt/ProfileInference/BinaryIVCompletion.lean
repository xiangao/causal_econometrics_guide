import ProfileInference.BinaryIVBounds

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

namespace Trial
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (D : Trial Ω)

/-- Assign t to the missing treated outcome of never-takers and 1-t to
the missing control outcome of always-takers. -/
def fill (t : ℝ) : State → State := fun s =>
  (s.1,fun d => if s.1 d = d then s.2 d else if d then t else 1-t)

def complete (t : ℝ) : Trial Ω :=
  { D with Y := fun d ω => (fill t (D.latent ω)).2 d }

theorem mFill (t : ℝ) : Measurable (fill t) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro d
  exact Measurable.ite (onArm (Z := fun s : State => s.1 d) measurable_fst.eval d)
    measurable_snd.eval measurable_const

theorem randomFill (h : D.Randomized P) (t : ℝ) : (D.complete t).Randomized P := by
  refine ⟨h.mz,h.mw,fun _ => ((mFill t).comp (D.mlatent h)).snd.eval,?_,h.overlap⟩
  exact h.indep.comp measurable_id (mFill t)

theorem boundedFill (b : D.bounded P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (D.complete t).bounded P := by
  intro d
  filter_upwards [b d] with ω hω
  simp only [complete,fill,latent]
  by_cases e : D.W d ω = d
  · simpa only [e,↓reduceIte] using hω
  simp only [e,↓reduceIte]
  cases d
  · change 1-t ∈ Set.Icc (0:ℝ) 1
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · exact ht

theorem sameData (hm : D.MonotoneUptake P) (t : ℝ) :
    (D.complete t).obs =ᵐ[P] D.obs := by
  filter_upwards [hm] with ω hω
  cases hz : D.Z ω <;> cases e₀ : D.W false ω <;> cases e₁ : D.W true ω <;>
    simp [obs,complete,outcome,uptake,hz,fill,latent,e₀,e₁] at hω ⊢

omit [MeasurableSpace Ω] in
theorem fillGain (t : ℝ) (ω : Ω) :
    (D.complete t).gain ω = D.base ω + t * D.room ω := by
  cases e₀ : D.W false ω <;> cases e₁ : D.W true ω <;>
    simp [gain,base,room,complete,fill,latent,response,top,bottom,bit,e₀,e₁] <;> ring

variable [IsProbabilityMeasure P]

theorem fillMean (h : D.Randomized P) (b : D.bounded P) (t : ℝ) :
    (D.complete t).ate P = D.lower P + t * D.width P := by
  obtain ⟨i,ei⟩ := D.lowerMean h b
  obtain ⟨j,ej⟩ := D.widthMean h
  unfold ate
  simp_rw [D.fillGain t]
  rw [integral_add i (j.const_mul t),integral_const_mul,ei,ej]

theorem attain (h : D.Randomized P) (b : D.bounded P) (hm : D.MonotoneUptake P)
    {x : ℝ} (hx : x ∈ Set.Icc (D.lower P) (D.lower P + D.width P)) :
    ∃ E : Trial Ω, E.Randomized P ∧ E.bounded P ∧ E.MonotoneUptake P ∧
      (E.obs =ᵐ[P] D.obs) ∧ E.ate P = x := by
  obtain ⟨hl,hu⟩ := hx
  suffices ∃ t ∈ Set.Icc (0:ℝ) 1, D.lower P + t * D.width P = x by
    obtain ⟨t,ht,e⟩ := this
    exact ⟨D.complete t,D.randomFill h t,D.boundedFill b ht,hm,D.sameData hm t,
      (D.fillMean h b t).trans e⟩
  by_cases hw : D.width P = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  have pos : 0 < D.width P := lt_of_le_of_ne (by linarith) (Ne.symm hw)
  exact ⟨(x-D.lower P)/D.width P,
    ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,
    by rw [div_mul_cancel₀ _ hw]; ring⟩

end Trial

end
end CausalEconometrics.BinaryIV
