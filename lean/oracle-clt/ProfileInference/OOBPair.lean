import ProfileInference.OOBBlock

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

def risk (P : Measure Ω) (f : Ω → ℝ) := ∫ t, f t ^ 2 ∂P

omit [IsProbabilityMeasure P] in
theorem pythagoras {a b : Ω → ℝ} (la : MemLp a 2 P) (lb : MemLp b 2 P)
    (h : ∫ t, a t * b t ∂P = 0) : risk P a ≤ risk P (a+b) := by
  have e (t) : (a+b) t ^ 2 = (a t^2+b t^2) + 2*(a t*b t) := by
    simp only [Pi.add_apply]; ring
  have ab : Integrable (fun t => a t*b t) P := la.integrable_mul lb
  simp only [risk,e]
  rw [integral_add (f := fun t => a t^2+b t^2) (la.integrable_sq.add lb.integrable_sq)
    (ab.const_mul 2),integral_add la.integrable_sq lb.integrable_sq,integral_const_mul,h,
    mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

variable {i j : ℕ}
namespace Rule
variable (R : Rule μ i)

theorem driftLp (s : Sample P μ U) (lp : MemLp (R.eval U) 2 P) : MemLp (R.drift U) 2 P := by
  have mb := measurableBlock s.meas R.train
  have mw := mb.prodMk (s.meas i)
  have int : MemLp (Function.uncurry R.d) 2
      (P.map (fun t => (block U R.train t,U i t))) :=
    (memLp_map_measure_iff R.meas.aestronglyMeasurable mw.aemeasurable).mpr lp
  rw [blockLaw s R.out] at int
  apply (memLp_map_measure_iff R.meanMeas.aestronglyMeasurable mb.aemeasurable).mp
  apply (memLp_two_iff_integrable_sq R.meanMeas.aestronglyMeasurable).mpr
  apply int.integrable_sq.integral_prod_left.mono'
    (R.meanMeas.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with b
  have h := variance_nonneg (R.d b) μ
  rw [variance_eq_sub (R.lp b)] at h
  change ‖R.mean b ^ 2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R.mean b))]
  exact sub_nonneg.mp h

theorem noiseLp (s : Sample P μ U) (lp : MemLp (R.eval U) 2 P) : MemLp (R.noise U) 2 P :=
  lp.sub (R.driftLp s lp)

theorem noiseRisk (s : Sample P μ U) (lp : MemLp (R.eval U) 2 P) :
    risk P (R.noise U) ≤ risk P (R.eval U) := by
  have a := R.noiseLp s lp
  have b := R.driftLp s lp
  simpa only [noise,sub_add_cancel] using pythagoras a b
    (R.orthogonal s (R.noDrift U) (a.integrable_mul b))

theorem differenceRisk (s : Sample P μ U) (T : Rule μ i)
    (lp : MemLp (R.eval U) 2 P) (lq : MemLp (T.eval U) 2 P) :
    risk P (R.noise U - T.noise U) ≤ risk P (R.eval U - T.eval U) := by
  have a := R.noiseLp s lp
  have b := T.noiseLp s lq
  have c := R.driftLp s lp
  have d := T.driftLp s lq
  have zero (g : Ω → ℝ) (av : Avoid U i g) (ig : MemLp g 2 P) :
      ∫ t, (R.noise U - T.noise U) t * g t ∂P = 0 := by
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (f := fun t => R.noise U t * g t) (g := fun t => T.noise U t * g t)
      (a.integrable_mul ig) (b.integrable_mul ig),R.orthogonal s av (a.integrable_mul ig),
      T.orthogonal s av (b.integrable_mul ig),sub_zero]
  have e : R.eval U - T.eval U =
      (R.noise U-T.noise U)+(R.drift U-T.drift U) := by unfold noise; abel
  rw [e]
  apply pythagoras (a.sub b) (c.sub d)
  simp only [Pi.sub_apply,mul_sub]
  erw [integral_sub (f := fun t => (R.noise U-T.noise U) t * R.drift U t)
      (g := fun t => (R.noise U-T.noise U) t * T.drift U t)
      ((a.sub b).integrable_mul c) ((a.sub b).integrable_mul d),
    zero _ (R.noDrift U) c,zero _ (T.noDrift U) d,sub_zero]

/-- Neither fitted score has to be independent of the other. Deleting
the other record in each training set cancels the three cross terms. -/
theorem pairBound (s : Sample P μ U) (ne : i ≠ j)
    (S : Rule μ j) (A : Rule μ i) (B : Rule μ j)
    (ha : j ∉ A.train) (hb : i ∉ B.train)
    (lr : MemLp (R.eval U) 2 P) (ls : MemLp (S.eval U) 2 P)
    (la : MemLp (A.eval U) 2 P) (lb : MemLp (B.eval U) 2 P) :
    (∫ t, R.noise U t * S.noise U t ∂P) ≤
      (risk P (R.eval U - A.eval U) + risk P (S.eval U - B.eval U))/2 := by
  have r := R.noiseLp s lr
  have v := S.noiseLp s ls
  have a := A.noiseLp s la
  have b := B.noiseLp s lb
  have split {x y z : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P) :
      (∫ t, (x-y) t*z t ∂P) = (∫ t, x t*z t ∂P) - ∫ t, y t*z t ∂P := by
    simp only [Pi.sub_apply,sub_mul]
    exact integral_sub (f := fun t => x t*z t) (g := fun t => y t*z t)
      (hx.integrable_mul hz) (hy.integrable_mul hz)
  let x := R.noise U - A.noise U
  let y := S.noise U - B.noise U
  have lx := r.sub a
  have ly := v.sub b
  have eq : (∫ t, x t*y t ∂P) = ∫ t, R.noise U t * S.noise U t ∂P := by
    unfold x y
    rw [split r a ly]
    simp only [mul_comm _ ((S.noise U - B.noise U) _)]
    rw [split v b r,split v b a,S.orthogonal s (A.noiseAvoid U ne.symm ha)
      (v.integrable_mul a),B.orthogonal s (A.noiseAvoid U ne.symm ha) (b.integrable_mul a)]
    simp only [mul_comm _ (R.noise U _)]
    rw [R.orthogonal s (B.noiseAvoid U ne hb) (r.integrable_mul b)]
    ring
  rw [← eq]
  have xy : Integrable (fun t => x t*y t) P := lx.integrable_mul ly
  have l : Integrable (fun t => x t^2+y t^2) P := lx.integrable_sq.add ly.integrable_sq
  have le := integral_mono (xy.const_mul 2) l (fun t => by
    change 2*(x t*y t) ≤ x t^2+y t^2
    nlinarith only [sq_nonneg (x t-y t)])
  rw [integral_const_mul,integral_add lx.integrable_sq ly.integrable_sq] at le
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (le.trans
    (add_le_add (R.differenceRisk s A lr la) (S.differenceRisk s B ls lb)))

end Rule

end
end CausalEconometrics.BLP.OOB
