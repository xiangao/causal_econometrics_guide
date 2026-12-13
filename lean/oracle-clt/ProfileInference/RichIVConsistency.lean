import ProfileInference.RichIVSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {S Ω : Type} {m : MeasurableSpace S} [m₀ : MeasurableSpace S]
  [MeasurableSpace Ω] {Q : Measure S} {P : Measure Ω} [IsProbabilityMeasure Q]
  {X : ℕ → Ω → S} {q : ℕ → ℕ → Ω → ℝ} {c : ℝ} {p : S → ℝ}
  {D : Trial S}

omit [IsProbabilityMeasure Q] in
theorem observed {Y g : S → ℝ} {Z : S → Bool} {r : Bool → S → ℝ}
    {C : Set S} (a : Assignment Q m Z p) (y : Response Q m Z C Y g r) :
    Measurable Y ∧ MemLp Y 2 Q := by
  rw [y.observed]
  unfold choose
  refine ⟨Trial.measurableSelect (U := r) a.mz
    (fun z => (y.meas z).mono a.sub le_rfl),?_⟩
  rw [Trial.selectEq]
  exact MemLp.piecewise (onArm a.mz true).nullMeasurableSet
    ((y.square true).restrict _) ((y.square false).restrict _)

theorem reciprocalL2 {g : S → ℝ} (mg : Measurable g) (pos : 0 < c)
    (hg : ∀ s, c ≤ g s) : MemLp (fun s => 1/g s) 2 Q := by
  apply MemLp.of_bound (measurable_const.div mg).aestronglyMeasurable (1/c)
  filter_upwards with s
  have e := pos.trans_le (hg s)
  rw [Real.norm_eq_abs,Pi.div_apply,abs_of_pos (one_div_pos.mpr e)]
  exact one_div_le_one_div_of_le pos (hg s)

def part (X : ℕ → Ω → S) (Z : S → Bool) (q : ℕ → ℕ → Ω → ℝ) (Y : S → ℝ)
    (n : ℕ) (ω : Ω) :=
  weighted n (fun i => Z (X i ω)) (fun i => q n i ω) (fun i => Y (X i ω))

/-- Equation 8 with a fitted instrument propensity. Positivity of the
denominator is a conclusion, so early zero denominators cause no problem. -/
theorem consistent (s : Sampling X P Q) (h : Model m D Q p)
    (fit : Prediction X P p q c) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, 0 < part X D.Z q D.received n ω) ∧
      Tendsto (fun n => part X D.Z q D.outcome n ω / part X D.Z q D.received n ω)
        atTop (𝓝 (D.late Q)) := by
  have a := h.assignment
  have ip : MemLp (fun s => 1/p s) 2 Q :=
    reciprocalL2 a.pMeas fit.pos (fun t => (fit.truth t).1)
  have ic : MemLp (fun s => 1/(1-p s)) 2 Q :=
    reciprocalL2 (g := fun s => 1-p s) (measurable_const.sub a.pMeas)
      fit.pos (fun t => by linarith [(fit.truth t).2])
  have iw : MemLp (inverse D.Z p) 2 Q := by
    classical
    have e : inverse D.Z p = {t | D.Z t = true}.piecewise (fun t => 1/p t)
        (fun t => -(1/(1-p t))) := by funext t; simp [inverse,Set.piecewise]
    rw [e]
    exact MemLp.piecewise (onArm a.mz true).nullMeasurableSet (ip.restrict _)
      (ic.neg.restrict _)
  obtain ⟨my,iy⟩ := observed a h.outcome
  obtain ⟨mw,jw⟩ := observed a h.treatment
  obtain ⟨eq,eh⟩ := h.ipsw ip ic
  have pos : 0 < moment Q (inverse D.Z p) D.received := eq.symm ▸ h.pos
  filter_upwards [s.limit fit a.mz a.pMeas my iy iw,
    s.limit fit a.mz a.pMeas mw jw iw] with ω y w
  rw [← eh]
  exact ⟨w.eventually (lt_mem_nhds pos),y.div w pos.ne'⟩

end
end CausalEconometrics.RichIV
