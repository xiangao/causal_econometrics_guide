import ProfileInference.EntropyDual

namespace CausalEconometrics.Entropy
open Regression
open ProfileInference (predictor)
open IPWRA (gram)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
    {x : I → J → ℝ} {p a : I → ℝ}

/-- The certificate assigns positive mass to every control, zero to
every treated row, and balances totals including the intercept. -/
def StrictBalance (x : I → J → ℝ) (a p : I → ℝ) :=
  ∃ v : I → ℝ, (∀ i, a i = 0 → 0 < v i) ∧ (∀ i, a i = 1 → v i = 0) ∧
    columns x v = columns x (treatedMass a p)

theorem momentsIff (x : I → J → ℝ) (a p : I → ℝ) (b : J → ℝ) :
    moments x a (p,b) = 0 ↔ columns x (controlMass x a p b) = columns x (treatedMass a p) := by
  suffices eq : moments x a (p,b) = columns x (controlMass x a p b) - columns x (treatedMass a p)
    from by rw [eq,sub_eq_zero]
  funext j
  simp only [moments,columns,controlMass,treatedMass,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finiteBalanceIff (x : I → J → ℝ) (hp : ∀ i, 0 < p i) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (∃ b, moments x a (p,b) = 0) ↔ StrictBalance x a p := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨controlMass x a p b,?_,?_,(momentsIff _ _ _ _).mp hb⟩
    · intro i h
      simp only [controlMass,h,sub_zero,mul_one]
      exact mul_pos (hp i) (Real.exp_pos _)
    · intro i h
      simp [controlMass,h]
  rintro ⟨v,pos,zero,bal⟩
  let z := fun i j => (1-a i)*x i j
  have witness : ∃ u, (∀ i, 0 < u i) ∧ columns z u = columns x v := by
    refine ⟨fun i => v i + a i,?_,?_⟩
    · intro i
      rcases ha i with hi|hi
      · simpa [hi] using pos i hi
      · simp [zero i hi,hi]
    · funext j
      apply Finset.sum_congr rfl
      intro i _
      rcases ha i with hi|hi
      · simp [z,hi]
      · simp [z,hi,zero i hi]
  obtain ⟨b,hb⟩ := (finiteTiltIff z hp _).mpr witness
  refine ⟨b,(momentsIff _ _ _ _).mpr (Eq.trans ?_ (hb.trans bal))⟩
  funext j
  apply Finset.sum_congr rfl
  intro i _
  rcases ha i with hi|hi
  · have eq : z i = x i := by ext j; simp [z,hi]
    simp [controlMass,eq,hi,odds,predictor]
  · simp [controlMass,z,hi]

/-- Test rank only on the rows receiving positive mass. -/
def Spans (x : I → J → ℝ) (a : I → ℝ) :=
  ∀ d : J → ℝ, (∀ i, a i = 1 → predictor x d i = 0) → d = 0

theorem gramInvertible {u : I → ℝ} (rank : Spans x a) (nn : ∀ i, 0 ≤ u i)
    (pos : ∀ i, a i = 1 → 0 < u i) : (gram x u).IsInvertible := by
  have ker (d) (hd : gram x u d = 0) : d = 0 := by
    rw [IPWRA.gramApply] at hd
    have zero := orthogonal hd d
    have zero : ∑ i, u i * (predictor x d i)^2 = 0 := by
      refine Eq.trans ?_ zero
      apply Finset.sum_congr rfl
      intro i _
      ring
    have all := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (nn i) (sq_nonneg (predictor x d i)))).mp zero
    apply rank
    intro i hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (all i (Finset.mem_univ _))).resolve_left (pos i hi).ne')
  have inj : Function.Injective (gram x u).toLinearMap := by
    intro d e h
    exact sub_eq_zero.mp (ker (d-e) (by rw [map_sub,sub_eq_zero]; exact h))
  have sur := (LinearMap.injective_iff_surjective (f := (gram x u).toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem Model.ofBalance (hp : ∀ i, 0 < p i) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (one : IPWRA.Includes x 1) (mass : 0 < share a p)
    (tr : Spans x a) (co : Spans x (1-a)) (cert : StrictBalance x a p) :
    Model x a p := by
  obtain ⟨b,hb⟩ := (finiteBalanceIff x hp ha).mpr cert
  refine ⟨hp,ha,one,mass,gramInvertible tr ?_ ?_,b,hb,gramInvertible co ?_ ?_⟩
  · intro i
    apply mul_nonneg (hp i).le
    rcases ha i with hi|hi <;> simp [hi]
  · intro i hi
    simpa [treatedMass,hi] using hp i
  · intro i
    refine mul_nonneg (mul_nonneg (hp i).le ?_) (Real.exp_pos _).le
    rcases ha i with hi|hi <;> simp [hi]
  · intro i hi
    change 1-a i = 1 at hi
    rw [controlMass,hi,mul_one]
    exact mul_pos (hp i) (Real.exp_pos _)

omit [Fintype J] in
/-- A floor certificate usually normalizes control weights to sum to
one. Multiply by the treated mass to obtain the regression convention. -/
theorem balanceFromFloor {v : I → ℝ} {δ : ℝ} (mass : 0 < share a p) (pos : 0 < δ)
    (floor : ∀ i, a i = 0 → δ ≤ v i) (zero : ∀ i, a i = 1 → v i = 0)
    (mean : ∀ j, columns x v j = columns x (treatedMass a p) j / share a p) :
    StrictBalance x a p := by
  refine ⟨fun i => v i * share a p,fun i hi => mul_pos (pos.trans_le (floor i hi)) mass,
    fun i hi => by simp [zero i hi],?_⟩
  funext j
  rw [← div_mul_cancel₀ (columns x (treatedMass a p) j) mass.ne',← mean]
  simp only [columns,Finset.sum_mul,mul_assoc]

end
end CausalEconometrics.Entropy
