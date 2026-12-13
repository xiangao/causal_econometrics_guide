import ProfileInference.BARTState

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {A S : Type} [MeasurableSpace A] [Fintype S] [DecidableEq S]

theorem measurableStep (Q : Proposal S) {w : A → S → ℝ}
    (h : ∀ s, Measurable (fun a => w a s)) (s t : S) :
    Measurable (fun a => Q.step (w a) s t) := by
  unfold Proposal.step Proposal.stay Proposal.move
  by_cases e : s = t <;> simp only [e,ite_true,ite_false] <;> fun_prop

theorem measurablePick {g : A → S} (m : ∀ s, MeasurableSet {x | g x = s})
    {f : S → A → ℝ} (h : ∀ s, Measurable (f s)) : Measurable (fun x => f (g x) x) := by
  have e : (fun x => f (g x) x) =
      fun x => ∑ s, if g x = s then f s x else 0 := by ext; simp
  rw [e]
  exact Finset.measurable_fun_sum _ fun s _ => Measurable.ite (m s) (h s) measurable_const

namespace Block
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (B : Block I S)
  (Q : Proposal S) (k : J)

def moveTree (f : B.Joint J → ℝ) (p : B.Joint J) :=
  (B.block k p).next Q (B.testAt k p f) (p.1 k).shape (p.1 k).value

section
omit [Fintype S] [DecidableEq S]
theorem measurableM (s : S) (j : B.labels s) :
    Measurable (fun p : B.Joint J => ((B.block k p).leaves s j).M) :=
  Finset.measurable_fun_sum (Data.units (B.route s) j)
    (f := fun i (p : B.Joint J) => Noise.prec p.2 * B.partialY k p.1 i)
    fun i _ => (Noise.measurable_prec.comp measurable_snd).mul
      ((B.measurable_partialY k i).comp measurable_fst)

theorem measurableB (s : S) (j : B.labels s) :
    Measurable (fun p : B.Joint J => ((B.block k p).leaves s j).b) :=
  Finset.measurable_fun_sum (Data.units (B.route s) j)
    (f := fun _ (p : B.Joint J) => Noise.prec p.2)
    fun _ _ => Noise.measurable_prec.comp measurable_snd

theorem measurableWeight (s : S) : Measurable (fun p : B.Joint J => (B.block k p).weight s) := by
  refine measurable_const.mul (Finset.measurable_fun_prod Finset.univ
    (f := fun j (p : B.Joint J) => ((B.block k p).leaves s j).factor) ?_)
  intro j _
  have hm := B.measurableM k s j
  have hb := B.measurableB k s j
  have hv : Measurable (fun p : B.Joint J => ((B.block k p).leaves s j).v) :=
    measurable_const (a := B.data.v)
  unfold Leaf.factor Leaf.logFactor Leaf.k
  fun_prop

theorem measurableSample (s : S) :
    Measurable (fun z : B.Joint J × (B.labels s → ℝ) =>
      B.put k z.1 (B.tree s (update ((B.block k z.1).leaves s) z.2))) := by
  apply Measurable.prodMk _ (by fun_prop)
  apply measurable_replace (by fun_prop)
  apply (B.measurable_tree s).comp
  apply Measurable.of_eval
  intro j
  have fst : Measurable (fun z : B.Joint J × (B.labels s → ℝ) => z.1) := measurable_fst
  have hm := (B.measurableM k s j).comp fst
  have hb := (B.measurableB k s j).comp fst
  have hp := (measurable_const (a := 1 / B.data.v)).add hb
  exact (hm.div hp).add (((measurable_pi_apply j).comp measurable_snd).div hp.sqrt)
end

theorem moveValid {f : B.Joint J → ℝ} (h : Valid f) : Valid (B.moveTree Q k f) := by
  let u := fun s (p : B.Joint J) (z : B.labels s → ℝ) =>
    f (B.put k p (B.tree s (update ((B.block k p).leaves s) z)))
  have hu (s : S) : Valid (fun p => ∫ z, u s p z ∂draws (B.labels s)) :=
    Valid.marginal (u := u s) (h.comp (B.measurableSample k s)) _
  let w := fun (p : B.Joint J) => (B.block k p).weight
  let a := fun s (p : B.Joint J) =>
    ∑ t, Q.step (w p) s t * ∫ z, u t p z ∂draws (B.labels t)
  constructor
  · refine measurablePick (g := fun p : B.Joint J => (p.1 k).shape)
      (f := a) (fun s =>
        ((measurable_pi_apply (X := fun _ : J => B.State) k).comp (measurable_fst (β := ℝ)))
          (B.shapeEvent s)) ?_
    intro s
    exact Finset.measurable_fun_sum _ fun t _ =>
      (measurableStep Q (w := w) (B.measurableWeight k) s t).mul (hu t).meas
  intro p
  let s := (p.1 k).shape
  have m := Q.stepNonneg (w p) (B.block k p).positiveWeight s
  change a s p ∈ Set.Icc 0 1
  exact ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (m t) ((hu t).range p).1),
    (Finset.sum_le_sum (fun t _ => mul_le_of_le_one_right (m t) ((hu t).range p).2)).trans
      (Q.rowSum (w p) s).le⟩

end Block

end
end CausalEconometrics.BART
