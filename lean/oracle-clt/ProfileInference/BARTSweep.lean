import ProfileInference.BARTScale

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

namespace Block
variable {I S J : Type} [Fintype I] [Fintype J] [DecidableEq J] (B : Block I S)
  [Fintype S] [DecidableEq S] (Q : Proposal S) (k : J)

theorem slotMove (p : B.Joint J) (f : B.Joint J → ℝ) :
    B.testAt k p (B.moveTree Q k f) = (B.block k p).next Q (B.testAt k p f) := by
  funext s x
  have e : B.partialY k (Function.update p.1 k (B.tree s x)) = B.partialY k p.1 :=
    congrArg (fun b : Block I S => b.data.r) (B.blockPut k p (B.tree s x))
  change (B.block k (B.put k p (B.tree s x))).next Q (B.testAt k (B.put k p (B.tree s x)) f)
    ((Function.update p.1 k (B.tree s x)) k).shape
    ((Function.update p.1 k (B.tree s x)) k).value = _
  simp only [Function.update_self, next, testAt, block, put, Function.update_idem,leaves,e]
  rfl

variable [Nonempty S]

theorem slotInvariant (p : B.Joint J) {f : B.Joint J → ℝ} (h : Valid f) :
    (∫ u, B.density (B.put k p u) * B.moveTree Q k f (B.put k p u) ∂B.treePrior) =
      ∫ u, B.density (B.put k p u) * f (B.put k p u) ∂B.treePrior := by
  rw [B.slotFormula k p (B.moveValid Q k h), B.slotFormula k p h,B.slotMove]
  have e := (B.block k p).blockInvariant Q (B.testAt k p f)
    (fun s => h.meas.comp ((B.measurable_put k p).comp (B.measurable_tree s)))
  exact (div_left_inj₀ (B.block k p).totalPos.ne').mp e

variable (N : Noise) (p : ∑ s, B.mass s = 1)
include p

theorem rawTree {f : B.Joint J → ℝ} (h : Valid f) :
    B.raw N (B.moveTree Q k f) = B.raw N f := by
  have := B.proper p
  have g := B.validDensity.mul (B.moveValid Q k h)
  have l := B.validDensity.mul h
  unfold raw reference
  rw [integral_prod_symm _ (g.integrable _),
      integral_prod_symm (fun a => B.density a * f a) (l.integrable _)]
  apply integral_congr_ae
  filter_upwards with t
  have m : Measurable (fun x : J → B.State => (x,t)) := measurable_id.prodMk measurable_const
  rw [integrateSlot B.treePrior k (g.comp m),integrateSlot B.treePrior k (l.comp m)]
  apply integral_congr_ae
  filter_upwards with x
  exact B.slotInvariant Q k (x,t) h

/-- Operators act on tests. The head of the list therefore updates
the state first, and the noise draw sees the final forest. -/
def sweep (order : List J) (f : B.Joint J → ℝ) :=
  order.foldr (B.moveTree Q) (B.moveNoise N f)

omit p [Nonempty S] in
theorem sweepValid (order : List J) {f : B.Joint J → ℝ} (h : Valid f) :
    Valid (B.sweep Q N order f) := by
  induction order with
  | nil => exact B.noiseValid N h
  | cons k l ih => exact B.moveValid Q k ih

theorem sweepInvariant (order : List J) {f : B.Joint J → ℝ} (h : Valid f) :
    B.target N (B.sweep Q N order f) = B.target N f := by
  unfold target
  congr 1
  induction order with
  | nil => exact B.rawNoise N p h
  | cons k l ih => exact (B.rawTree Q k N p (B.sweepValid Q N l h)).trans ih

theorem forestInvariant (m : ℕ) (M : S → Menu) (dest : ∀ s, (M s).Action → Option S)
    {f : B.Joint (Fin m) → ℝ} (h : Valid f) :
    B.target N (B.sweep (sampler M dest) N (List.finRange m) f) = B.target N f :=
  B.sweepInvariant (sampler M dest) N p _ h

theorem eventInvariant (m : ℕ) (M : S → Menu) (dest : ∀ s, (M s).Action → Option S)
    (E : Set (B.Joint (Fin m))) (me : MeasurableSet E) :
    let one := fun _ : B.Joint (Fin m) => (1 : ℝ)
    let run := B.sweep (sampler M dest) N (List.finRange m)
    B.original N (run (E.indicator one)) / B.original N one =
      B.original N (E.indicator one) / B.original N one := by
  intro one run
  have h : Valid (E.indicator one) := by
    refine ⟨measurable_const.indicator me,fun x => ?_⟩
    classical
    rw [Set.indicator_apply]
    split <;> simp [one]
  rw [B.originalTarget N p (B.sweepValid (sampler M dest) N _ h),B.originalTarget N p h]
  exact B.forestInvariant N p m M dest h

end Block

theorem Noise.gammaPositive (a b : ℝ) : ∀ᵐ t ∂gammaMeasure a b, 0 < t := by
  rw [gammaMeasure,ae_withDensity_iff (show Measurable (gammaPDF a b) from
    (measurable_gammaPDFReal _ _).ennreal_ofReal)]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  intro hn
  exact (lt_or_gt_of_ne ht).resolve_left fun h => hn (gammaPDF_of_neg h)

/-- Each normal observation contributes a square root of precision.
The common constant (2π)^(-n/2) cancels from posterior ratios. -/
theorem Block.precisionPower {I J S : Type} [Fintype I] [Fintype J]
    (B : Block I S) (x : J → B.State) {t : ℝ} (ht : 0 < t) :
    (∏ i, Real.sqrt t * Real.exp (-t * (B.data.r i - ∑ j, B.predict i (x j))^2/2)) =
      t ^ ((Fintype.card I : ℝ)/2) * B.density (x,t) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast ht.le,show (1/2 : ℝ)*Fintype.card I = Fintype.card I / (2 : ℝ) by ring]
  simp only [Block.density,Noise.kernel,Noise.prec,ite_eq_left ht,Block.rss,
    Finset.mul_sum,Finset.sum_div,Real.exp_sum]

end
end CausalEconometrics.BART
