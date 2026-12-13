import ProfileInference.EntropyJointCoverage

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Regression Bootstrap
open ProfileInference (predictor)
noncomputable section

variable {I J H Ω : Type*} [Fintype I] [Fintype J] {a p y : I → ℝ}

section Columns
variable [DecidableEq J]

/-- The package has a negative exponent and uses treated minus weighted
control totals, so reversing both signs gives this same difference. -/
theorem balanceColumn (x : I → J → ℝ) (a q : I → ℝ) (b : J → ℝ) (ε : ℝ) (j k : J) :
    let t := width ε (b j)
    (moments x a (q,b + Pi.single j t) k - moments x a (q,b - Pi.single j t) k) / (2*t) =
      cross (difference x ε b) x (controlMass x a q b) (Pi.single j 1) k := by
  intro t
  rw [crossApply]
  simp only [moments,columns,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have unit : predictor (difference x ε b) (Pi.single j 1) i = difference x ε b i j := by
    simp [predictor,Pi.single_apply,ite_mul]
  rw [unit,controlMass,mul_assoc (q i * (1-a i)),← centeredWeight]
  unfold t
  ring

/-- Cross derivative of the observed-minus-fitted control score with
respect to the positive tilt. The package coefficient reverses its sign. -/
theorem outcomeColumn (x : I → J → ℝ) (a y q : I → ℝ) (b c : J → ℝ) (ε : ℝ) (j k : J) :
    let t := width ε (b j)
    let score := fun d => columns x (fun i => controlMass x a q d i * (y i - predictor x c i))
    (score (b + Pi.single j t) k - score (b - Pi.single j t) k) / (2*t) =
      cross (difference x ε b) x (fun i => controlMass x a q b i * (y i - predictor x c i))
        (Pi.single j 1) k := by
  intro t score
  rw [crossApply]
  simp only [score,columns,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have unit : predictor (difference x ε b) (Pi.single j 1) i = difference x ε b i j := by
    simp [predictor,Pi.single_apply,ite_mul]
  rw [unit]
  have eq := centeredWeight x ε b i j
  dsimp only at eq
  unfold controlMass t
  linear_combination (norm := ring) (x i k * q i * (1-a i) * (y i - predictor x c i)) * eq
end Columns

variable [Fintype H] [DecidableEq H] {f : I → H} {m₁ m₀ : H → ℝ} {z : H → J → ℝ}

/-- If the control mean is correct, every profile function is
orthogonal to control residuals. The finite-difference columns qualify. -/
theorem profileCorrection (h : Model (z ∘ f) a p) (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀) (D : H → J → ℝ) :
    let x := z ∘ f
    correction x (D ∘ f) (treatedMass a p) (controlMass x a p (tilt x a p)) y
      (rootFit x a y p).2.2 = 0 := by
  intro x
  let b := tilt x a p
  have fit := means.predict (h.controls h.localFit.1 rfl).fit
    (s := fun u => (odds z b u)⁻¹) (fun _ => rfl) correct
  have eq : columns (D ∘ f) (fun i => controlMass x a p b i *
      (y i - predictor x (rootFit x a y p).2.2 i)) = 0 := by
    funext j
    refine Eq.trans ?_ (means.test (fun u => odds z b u * D u j))
    apply Finset.sum_congr rfl
    intro i _
    have pred : predictor x (rootFit x a y p).2.2 i = m₀ (f i) := fit i
    simp only [pred]
    simp only [x,controlMass,odds,predictor,Function.comp_apply,Pi.sub_apply,Pi.one_apply]
    ring
  unfold correction
  have one : predictor x (lever x (treatedMass a p) (controlMass x a p (tilt x a p))) = 1 :=
    (rootLevers h).2
  simp only [one,Pi.one_apply,mul_one]
  unfold b at eq
  rw [eq,map_zero]

theorem differenceLimit (h : Model (z ∘ f) a p) (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀) (ε : ℝ) (full : Bool) :
    working full (z ∘ f) a y p (difference (z ∘ f) ε) = limitVariance full (z ∘ f) a y p := by
  let x := z ∘ f
  have eq : correction x (difference x ε (tilt x a p)) (treatedMass a p)
      (controlMass x a p (tilt x a p)) y (rootFit x a y p).2.2 = 0 :=
    profileCorrection h means correct (difference z ε (tilt x a p))
  have same : ∀ i, influence full x (difference x ε (tilt x a p)) a y p (rootFit x a y p) i =
      influence full x x a y p (rootFit x a y p) i := by
    intro i
    have zero : correction x x (treatedMass a p)
        (controlMass x a p (tilt x a p)) y (rootFit x a y p).2.2 = 0 := zeroCorrection h y
    simp only [rootFit] at eq zero
    simp only [influence,rootFit,eq,zero]
  refine Eq.trans ?_ (exactSandwich h y full)
  change sandwich full x (difference x ε (tilt x a p)) a y p (rootFit x a y p) =
    sandwich full x x a y p (rootFit x a y p)
  simp only [sandwich,same]

variable [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {r : Rule I J} {ε : ℝ}

theorem differenceRows (sample : UniformSeeds P U) (hp : Weights p)
    (h : Model (z ∘ f) a p) (tr : IPWRA.CellMeans f a y p m₁) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₁ ∧ IPWRA.Includes z m₀)
    (small : Precision P U (z ∘ f) a y p r) (jac : Regular (z ∘ f) a p (difference (z ∘ f) ε))
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    Covers P U p (result (z ∘ f) a r) (varianceAt false (z ∘ f) a y r (difference (z ∘ f) ε))
      (fitted U p (rowTarget a (fun i => m₁ (f i) - m₀ (f i)))) c c := by
  have eq : working false (z ∘ f) a y p (difference (z ∘ f) ε) = fixedVariance (z ∘ f) a y p :=
    differenceLimit h co correct.2 ε false
  have cov := treatedRows sample hp z h tr co correct small jac pos (eq.symm ▸ pos) hc
  rw [eq,div_self (Real.sqrt_pos.mpr pos).ne',mul_one] at cov
  exact cov

theorem differencePopulation (sample : UniformSeeds P U) (hp : Weights p)
    (h : Model (z ∘ f) a p) (co : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀) (small : Precision P U (z ∘ f) a y p r)
    (jac : Regular (z ∘ f) a p (difference (z ∘ f) ε))
    (pos : 0 < fixedVariance (z ∘ f) a y p) {c : ℝ} (hc : 0 ≤ c) :
    let V := fullVariance (z ∘ f) a y p
    let W := fixedVariance (z ∘ f) a y p
    let covered := fun full => Covers P U p (result (z ∘ f) a r)
      (varianceAt full (z ∘ f) a y r (difference (z ∘ f) ε)) (fun _ _ => target f a y m₀ p) c
    covered true c ∧ covered false (c * (Real.sqrt W / Real.sqrt V)) := by
  intro V W covered
  have vp : 0 < V := add_pos_of_pos_of_nonneg pos (Finset.sum_nonneg
    (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _)))
  have law := population sample hp z h co (Or.inl correct) small jac
  have eq := differenceLimit h co correct ε
  have full := law true vp (by rw [eq]; exact vp) hc
  have fixed := law false vp (by rw [eq]; exact pos) hc
  simp only [eq,limitVariance,ite_true,Bool.false_eq_true,ite_false] at full fixed
  rw [div_self (Real.sqrt_pos.mpr vp).ne',mul_one] at full
  exact ⟨full,fixed⟩

end
end CausalEconometrics.Entropy.Joint
