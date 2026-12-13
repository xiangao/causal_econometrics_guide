import ProfileInference.HoldoutPolicy

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

namespace Rule
variable (A : Rule X) (E : Evaluation μ x)

def mass (μ : Measure Z) (x : Z → X) := ∫ z, A.take (x z) ∂μ
def numerator (z : Z) := A.take (x z)*E.score z
def target := (∫ z, A.take (x z)*E.effect (x z) ∂μ) / A.mass μ x
def centeredRow (z : Z) := A.numerator E z - A.take (x z)*A.target E
def row (z : Z) := A.centeredRow E z / A.mass μ x

omit [IsProbabilityMeasure μ] in
theorem numLp : MemLp (A.numerator E) 2 μ := weightedLp A.column E.lp E.mx

omit [IsProbabilityMeasure μ] in
theorem numMeas : Measurable (A.numerator E) := (A.meas.comp E.mx).mul E.ms

omit [IsProbabilityMeasure μ] in
theorem rowMeas : Measurable (A.centeredRow E) :=
  (A.numMeas E).sub ((A.meas.comp E.mx).mul measurable_const)

theorem memberLp (mx : Measurable x) : MemLp (A.take ∘ x) 2 μ :=
  MemLp.of_bound (A.meas.comp mx).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact A.column.unit (x z))

theorem centeredLp : MemLp (A.centeredRow E) 2 μ :=
  (A.numLp E).sub ((A.memberLp (μ := μ) E.mx).mul_const _)

theorem zero (pos : 0 < A.mass μ x) : (∫ z, A.centeredRow E z ∂μ) = 0 := by
  have i := (A.numLp E).integrable (by norm_num)
  have j := ((A.memberLp (μ := μ) E.mx).integrable (by norm_num)).mul_const (A.target E)
  have e : (∫ z, A.numerator E z ∂μ) = ∫ z, A.take (x z)*E.effect (x z) ∂μ :=
    E.valid A.column
  unfold centeredRow
  erw [integral_sub i j,integral_mul_const,e]
  change _ - A.mass μ x * A.target E = 0
  rw [target,mul_div_cancel₀ _ pos.ne',sub_self]

def members (x : Z → X) (U : ℕ → Ω → Z) (i : ℕ) (t : Ω) := A.take (x (U i t))

omit [IsProbabilityMeasure P] in
theorem study (s : Sample P μ U) (pos : 0 < A.mass μ x) :
    Study P (A.members x U) (fun i => A.numerator E ∘ U i) (A.target E) (A.mass μ x) := by
  have law (i) := (s.law i).identDistrib HasLaw.id
  have ident (i) := (s.law i).identDistrib (s.law 0)
  have ma := A.meas.comp E.mx
  exact {
    ma := fun i => ma.comp (s.meas i)
    ms := fun i => (A.numMeas E).comp (s.meas i)
    binary := fun _ _ => A.binary _
    treatment := fun _ _ ne => (s.ind.indepFun ne).comp ma ma
    same := fun i => (ident i).comp ma
    fraction := ((law 0).comp ma).integral_eq
    pos := pos
    moment := ((law 0).comp (A.rowMeas E)).memLp_iff.mpr (A.centeredLp E)
    indep := s.ind.comp (fun _ => A.centeredRow E) (fun _ => A.rowMeas E)
    ident := fun i => (ident i).comp (A.rowMeas E)
    center := (((law 0).comp (A.rowMeas E)).integral_eq).trans (A.zero E pos) }

def reported (U : ℕ → Ω → Z) :=
  estimate (A.members x U) (observations U (A.numerator E))

def rows (U : ℕ → Ω → Z) :=
  influence (A.members x U) (observations U (A.numerator E))

theorem expansion (s : Sample P μ U) (pos : 0 < A.mass μ x) :
    Expansion P μ U (A.row E) (A.reported E U) (A.rows E U) (A.target E) := by
  have h := A.study E s pos
  obtain ⟨r,m⟩ := exactRows (U := U) (P := P) (A.numerator E)
  have mf (n i) : Measurable (observations U (A.numerator E) n i) :=
    (A.numMeas E).comp (s.meas i)
  have ma := h.ma
  refine ⟨(A.rowMeas E).div_const _,?_,?_,?_,?_,h.linearize mf r,h.normalizedRows mf r m⟩
  · intro n
    unfold reported estimate share scoreMean
    fun_prop
  · intro n i
    unfold rows influence ATT.residual estimate share scoreMean
    fun_prop
  · unfold row
    simp only [div_eq_mul_inv]
    exact (A.centeredLp E).mul_const _
  unfold row
  rw [integral_div,A.zero E pos,zero_div]

end Rule

end
end CausalEconometrics.Holdout
