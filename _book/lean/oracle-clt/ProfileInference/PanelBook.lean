import ProfileInference.PanelExample

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

open TwoTypes

abbrev Draw := (Time → Bool) × Shocks

def probability (z : Profile) : Chance :=
  ⟨propensity z.1,(Real.sigmoid_pos _).le,(Real.sigmoid_lt_one _).le⟩

theorem independentDraw (p : Chance) :
    Assignment ((paths p).prod shocks) (fun i (t : Draw) => draw i t.1) p.val := by
  have h := independent p
  refine ⟨fun i => (h.meas i).comp measurable_fst,fun i t => h.binary i t.1,?_,?_⟩
  · intro j
    rw [integral_fun_fst (draw j),h.mean]
    simp
  intro i j ne
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ms mt
  have a := h.meas i ms
  have b := h.meas j mt
  have m : MeasurePreserving Prod.fst ((paths p).prod shocks) (paths p) := measurePreserving_fst
  erw [m.measure_preimage (a.inter b).nullMeasurableSet,
    m.measure_preimage a.nullMeasurableSet,m.measure_preimage b.nullMeasurableSet]
  exact (h.ind ne).measure_inter_preimage_eq_mul s t ms mt

/-- The full conditional law used by the chapter, including fresh,
independent Gaussian outcome errors at each period. -/
def book : Design Draw where
  P z := (paths (probability z)).prod shocks
  prob _ := inferInstance
  W _ i t := draw i t.1
  ε _ i t := t.2 i
  assign z := independentDraw (probability z)
  noise _ i := (coordinate i).comp_snd _
  zero z i := by
    rw [integral_fun_snd (fun u : Shocks => u i)]
    change _ • (∫ u, EuclideanSpace.proj (𝕜 := ℝ) i (id u) ∂shocks) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (IsGaussian.integrable_id (μ := shocks))]
    simp [integral_id_stdGaussian,shocks]
  cross z i j := by
    erw [integral_prod_mul (dm draw i) (fun u : Shocks => u j),
      (independent (probability z)).zero,zero_mul]

theorem bookATE (i : Time) :
    (∫ z, (∫ t, book.oracle z i t ∂book.P z) ∂profiles) = 1/2 := by
  rw [book.oracleMean,effectMean]

end
end CausalEconometrics.Panel
