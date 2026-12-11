import Mathlib

namespace CausalEconometrics.GraphIdentification

/-- Chapter 3. In the finite latent-variable front-door model, joint u a
is the joint mass of U and A, med a m is the mediator kernel, and y u m
is the outcome mean. The mediator kernel depends only on A and the outcome
kernel only on U and M. The inner adjustment removes selection on U.
The outer sum then uses the mediator distribution under the intervention. -/
theorem frontDoor {U A M : Type*} [Fintype U] [Fintype A] [Fintype M]
    (joint : U → A → ℝ) (med : A → M → ℝ) (y : U → M → ℝ) (target : A)
    (arm : ∀ a, 0 < ∑ u, joint u a) (cell : ∀ a m, 0 < med a m) :
    (∑ m, med target m * ∑ a, (∑ u, joint u a) *
       ((∑ u, joint u a * med a m * y u m) / (∑ u, joint u a * med a m))) =
    ∑ m, med target m * ∑ u, (∑ a, joint u a) * y u m := by
  have cancel (a : A) (m : M) :
      (∑ u, joint u a) * ((∑ u, joint u a * med a m * y u m) /
        (∑ u, joint u a * med a m)) = ∑ u, joint u a * y u m := by
    simp_rw [show ∀ u, joint u a * med a m * y u m =
      joint u a * y u m * med a m by intro u; ring]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    field_simp [ne_of_gt (arm a), ne_of_gt (cell a m)]
    ring
  simp_rw [cancel]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

open MeasureTheory

/-- Equation 2 with an arbitrary latent law, including the simulation's
continuous Gaussian confounder. q is the treatment kernel given U. -/
theorem frontDoorLatentLaw {U A M : Type*} [MeasurableSpace U] [Fintype A] [Fintype M]
    (μ : Measure U) [IsProbabilityMeasure μ] (q : A → U → ℝ)
    (med : A → M → ℝ) (y : M → U → ℝ) (target : A)
    (total : ∀ u, ∑ a, q a u = 1)
    (mom : ∀ a m, Integrable (fun u => q a u * y m u) μ)
    (arm : ∀ a, 0 < ∫ u, q a u ∂μ) (cell : ∀ a m, 0 < med a m) :
    (∑ m, med target m * ∑ a, (∫ u, q a u ∂μ) *
      ((∫ u, med a m * (q a u * y m u) ∂μ) / (∫ u, med a m * q a u ∂μ))) =
    ∑ m, med target m * ∫ u, y m u ∂μ := by
  have cancel (a : A) (m : M) :
      (∫ u, q a u ∂μ) * ((∫ u, med a m * (q a u * y m u) ∂μ) /
        (∫ u, med a m * q a u ∂μ)) = ∫ u, q a u * y m u ∂μ := by
    simp only [integral_const_mul]
    field_simp [(arm a).ne', (cell a m).ne']
    ring
  simp_rw [cancel]
  apply Finset.sum_congr rfl
  intro m _
  rw [← integral_finset_sum _ (fun a _ => mom a m)]
  simp_rw [← Finset.sum_mul, total, one_mul]

/-- For one intervention, the observed cell means are needed only at
mediator values that receive positive mass under that intervention. -/
theorem frontDoorTargetSupport {U A M : Type*} [MeasurableSpace U] [Fintype A] [Fintype M]
    (μ : Measure U) [IsProbabilityMeasure μ] (q : A → U → ℝ)
    (med mean : A → M → ℝ) (y : M → U → ℝ) (target : A)
    (total : ∀ u, ∑ a, q a u = 1) (mom : ∀ a m, Integrable (fun u => q a u * y m u) μ)
    (nonneg : ∀ m, 0 ≤ med target m)
    (support : ∀ m, 0 < med target m → ∀ a, 0 < med a m)
    (cells : ∀ a m, mean a m * (∫ u, med a m * q a u ∂μ) =
      ∫ u, med a m * (q a u * y m u) ∂μ) :
    (∑ m, med target m * ∑ a, (∫ u, q a u ∂μ) * mean a m) =
      ∑ m, med target m * ∫ u, y m u ∂μ := by
  apply Finset.sum_congr rfl
  intro m _
  rcases (nonneg m).eq_or_lt with zero | pos
  · simp [zero.symm]
  congr 1
  have cancel (a : A) : (∫ u, q a u ∂μ) * mean a m = ∫ u, q a u * y m u ∂μ := by
    have eq := cells a m
    simp only [integral_const_mul] at eq
    apply mul_left_cancel₀ (support m pos a).ne'
    calc
      _ = mean a m * (med a m * ∫ u, q a u ∂μ) := by ring
      _ = _ := eq
  simp_rw [cancel]
  rw [← integral_finset_sum _ (fun a _ => mom a m)]
  simp_rw [← Finset.sum_mul, total, one_mul]

/-- One missing mediator cell. U and the mediator coin are independent fair
bits, A = U, M = A AND coin. Outcome risk at U=false,M=true is unrestricted;
all three observed configurations have zero risk. -/
theorem frontDoorMissingCellRange (effect : ℝ) :
    let risk := fun (t : ℝ) (u m : Bool) => if !u && m then t else 0
    let observed := fun (t : ℝ) (a m y : Bool) =>
      ∑ u : Bool, ∑ c : Bool, if u = a ∧ (u && c) = m then
        (if y then risk t u m else 1-risk t u m)/4 else 0
    let intervene := fun (t : ℝ) (a : Bool) =>
      ∑ u : Bool, ∑ c : Bool, risk t u (a && c)/4
    (∃ t ∈ Set.Icc (0 : ℝ) 1, observed t = observed 0 ∧
      intervene t true - intervene t false = effect) ↔ effect ∈ Set.Icc 0 (1/4) := by
  intro risk observed intervene
  have obs (t : ℝ) : observed t = observed 0 := by
    funext a m y
    cases a <;> cases m <;> cases y <;> norm_num [observed,risk,Fintype.sum_bool]
  have contrast (t : ℝ) : intervene t true - intervene t false = t/4 := by
    simp [intervene,risk,Fintype.sum_bool]
  constructor
  · rintro ⟨t,ht,_,h⟩
    rw [contrast] at h
    constructor <;> linarith [ht.1,ht.2]
  · intro h
    refine ⟨4*effect,⟨by linarith [h.1],by linarith [h.2]⟩,obs _,?_⟩
    rw [contrast]
    ring

/-- Binary front-door contrast with M always zero under control. The one
missing risk has coefficient (1-p)*m, where p is treatment prevalence and
m is mediator uptake among treated subjects. -/
theorem frontDoorSingleCellBounds (p m y₀₀ y₁₀ y₁₁ effect : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) :
    let lower := m*(p*(y₁₁-y₁₀)-(1-p)*y₀₀)
    (∃ risk ∈ Set.Icc (0 : ℝ) 1,
      effect = m*((1-p)*(risk-y₀₀)+p*(y₁₁-y₁₀))) ↔
      effect ∈ Set.Icc lower (lower+(1-p)*m) := by
  intro lower
  let w := (1-p)*m
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr hp.2) hm.1
  have split (r : ℝ) : m*((1-p)*(r-y₀₀)+p*(y₁₁-y₁₀)) = lower+w*r := by
    dsimp [lower,w]; ring
  simp_rw [split]
  change _ ↔ effect ∈ Set.Icc lower (lower+w)
  constructor
  · rintro ⟨r,hr,rfl⟩
    constructor <;> nlinarith only [mul_nonneg hw hr.1,mul_nonneg hw (sub_nonneg.mpr hr.2)]
  · intro h
    rcases hw.eq_or_lt with e | pos
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      linarith [h.1,h.2]
    · refine ⟨(effect-lower)/w,⟨div_nonneg (sub_nonneg.mpr h.1) hw,
        (div_le_one pos).2 (by linarith [h.2])⟩,?_⟩
      field_simp

/-- For the missing arm–mediator cells, w is the arm share times the change
in mediator probability. Holding observed terms fixed, the range of the
contrast has width equal to the sum of absolute missing-cell weights. -/
theorem frontDoorMissingCells {I : Type*} [Fintype I] (w : I → ℝ) (known effect : ℝ) :
    let lower := known + ∑ i, min (w i) 0
    let width := ∑ i, |w i|
    (∃ risk : I → ℝ, (∀ i, risk i ∈ Set.Icc (0 : ℝ) 1) ∧
      effect = known + ∑ i, w i * risk i) ↔ effect ∈ Set.Icc lower (lower+width) := by
  intro lower width
  have hw : 0 ≤ width := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
  constructor
  · rintro ⟨r,hr,rfl⟩
    have bounds (i) : min (w i) 0 ≤ w i*r i ∧ w i*r i ≤ min (w i) 0 + |w i| := by
      rcases le_total 0 (w i) with pos | neg
      · rw [min_eq_right pos,abs_of_nonneg pos]
        constructor <;> nlinarith only [mul_nonneg pos (hr i).1,mul_nonneg pos (sub_nonneg.mpr (hr i).2)]
      · rw [min_eq_left neg,abs_of_nonpos neg]
        constructor <;> nlinarith only [mul_nonpos_of_nonpos_of_nonneg neg (hr i).1,
          mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr (hr i).2)]
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).2)
    rw [Finset.sum_add_distrib] at hi
    exact ⟨add_le_add_left (Finset.sum_le_sum (fun i _ => (bounds i).1)) _,by dsimp [lower,width]; linarith⟩
  · intro h
    obtain ⟨p,hp,eq⟩ : ∃ p ∈ Set.Icc (0 : ℝ) 1, effect = lower+width*p := by
      rcases hw.eq_or_lt with zero | pos
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [h.1,h.2]⟩
      · refine ⟨(effect-lower)/width,⟨div_nonneg (sub_nonneg.mpr h.1) hw,
          (div_le_one pos).2 (by linarith [h.2])⟩,by field_simp⟩
    let r := fun i => if 0 ≤ w i then p else 1-p
    refine ⟨r,fun i => ?_,?_⟩
    · dsimp [r]; split
      · exact hp
      · constructor <;> linarith [hp.1,hp.2]
    · have cell (i) : w i*r i = min (w i) 0 + |w i| * p := by
        by_cases pos : 0 ≤ w i
        · simp [r,pos,min_eq_right pos,abs_of_nonneg pos]
        · simp [r,pos,min_eq_left (le_of_not_ge pos),abs_of_nonpos (le_of_not_ge pos)]; ring
      simp_rw [cell]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← add_assoc]
      exact eq

/-- Realize every missing-risk completion in a front-door model by letting
the hidden type equal the natural treatment. After intervention, its law
stays fixed and the mediator follows the assigned treatment kernel. -/
theorem frontDoorCompletionWitness {A M : Type*} [Fintype A] [Fintype M]
    [DecidableEq A] (share : A → ℝ) (med risk fill : A → M → ℝ)
    (treated control : A) :
    let completed := fun u m => if share u * med u m = 0 then fill u m else risk u m
    (∀ a m (y : Bool), (∑ u, (if u = a then share u else 0) * med a m *
      (if y then completed u m else 1-completed u m)) =
      share a * med a m * (if y then risk a m else 1-risk a m)) ∧
    ((∑ m, med treated m * ∑ u, share u * completed u m) -
     (∑ m, med control m * ∑ u, share u * completed u m)) =
      ∑ m, ∑ u, ((med treated m-med control m)*share u) * completed u m := by
  classical
  intro completed
  constructor
  · intro a m y
    have collapse (u : A) : (if u = a then share u else 0) * med a m *
        (if y then completed u m else 1-completed u m) =
        if u = a then share a * med a m * (if y then completed a m else 1-completed a m) else 0 := by
      by_cases h : u = a <;> simp [h]
    simp_rw [collapse]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases z : share a * med a m = 0
    · simp only [z,zero_mul]
    · simp only [completed,if_neg z]
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← sub_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring

/-- Collapse any finite hidden-type model into completed arm-specific
risks. Their values are bounded even for unobserved mediator cells. -/
theorem frontDoorModelCompletion {U A M : Type*} [Fintype U] [Fintype A] [Fintype M]
    (joint : U → A → ℝ) (med : A → M → ℝ) (y : U → M → ℝ)
    (mass : ∀ u a, 0 ≤ joint u a) (risk : ∀ u m, y u m ∈ Set.Icc (0 : ℝ) 1)
    (arm : ∀ a, 0 < ∑ u, joint u a) :
    let share := fun a => ∑ u, joint u a
    ∃ r : A → M → ℝ, (∀ a m, r a m ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a m, (share a * med a m) * r a m = ∑ u, joint u a * med a m * y u m) ∧
      ∀ t, (∑ m, med t m * ∑ u, (∑ a, joint u a) * y u m) =
        ∑ m, med t m * ∑ a, share a * r a m := by
  intro share
  let r := fun a m => (∑ u, joint u a * y u m) / share a
  have cancel (a m) : share a * r a m = ∑ u, joint u a * y u m := by
    dsimp only [r]
    field_simp [show share a ≠ 0 from (arm a).ne']
  refine ⟨r,?_,?_,?_⟩
  · intro a m
    refine ⟨div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (mass u a) (risk u m).1)
      (arm a).le,(div_le_one (arm a)).2 ?_⟩
    exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (mass u a) (risk u m).2
  · intro a m
    rw [mul_right_comm, cancel, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro t
    simp_rw [cancel]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]

/-- With an arbitrary latent law, average the binary risk against each
arm's latent distribution. This fills even cells of zero mediator mass. -/
theorem frontDoorLatentCompletion {U A M : Type*} [MeasurableSpace U] [Fintype A] [Fintype M]
    (μ : Measure U) [IsProbabilityMeasure μ] (q : A → U → ℝ)
    (med : A → M → ℝ) (y : M → U → ℝ)
    (nonneg : ∀ a u, 0 ≤ q a u) (total : ∀ u, ∑ a, q a u = 1)
    (risk : ∀ m u, y m u ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, Integrable (q a) μ) (mom : ∀ a m, Integrable (fun u => q a u * y m u) μ)
    (arm : ∀ a, 0 < ∫ u, q a u ∂μ) :
    let share := fun a => ∫ u, q a u ∂μ
    ∃ r : A → M → ℝ, (∀ a m, r a m ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a m, (share a * med a m) * r a m = ∫ u, med a m * (q a u * y m u) ∂μ) ∧
      ∀ t, (∑ m, med t m * ∫ u, y m u ∂μ) = ∑ m, med t m * ∑ a, share a * r a m := by
  intro share
  let r := fun a m => (∫ u, q a u * y m u ∂μ) / share a
  have cancel (a m) : share a * r a m = ∫ u, q a u * y m u ∂μ := by
    dsimp only [r]
    field_simp [show share a ≠ 0 from (arm a).ne']
  refine ⟨r,?_,?_,?_⟩
  · intro a m
    exact ⟨div_nonneg (integral_nonneg fun u => mul_nonneg (nonneg a u) (risk m u).1)
      (arm a).le,(div_le_one (arm a)).2 (integral_mono (mom a m) (hq a)
        (fun u => mul_le_of_le_one_right (nonneg a u) (risk m u).2))⟩
  · intro a m
    rw [mul_right_comm,cancel,integral_const_mul,mul_comm]
  · intro t
    simp_rw [cancel]
    apply Finset.sum_congr rfl
    intro m _
    rw [← integral_finset_sum _ (fun a _ => mom a m)]
    simp_rw [← Finset.sum_mul,total,one_mul]

/-- Binary bow model. U is fair, A = U observationally. Conditional on
the assigned A and U, Y is Bernoulli with the given success probability. -/
def bowRisk (t : ℚ) (a u : Bool) : ℚ :=
  if a = u then (if a then 3/4 else 1/4) else (if a then t else 1-t)

/-- The full observable joint probability table P(A=a,Y=y). -/
def bowObserved (t : ℚ) (a y : Bool) : ℚ :=
  (if y then bowRisk t a a else 1 - bowRisk t a a) / 2

/-- The intervention contrast averages over both values of the latent U. -/
def bowATE (t : ℚ) : ℚ :=
  ((bowRisk t true false + bowRisk t true true) -
   (bowRisk t false false + bowRisk t false true)) / 2

theorem bowPositiveWitness :
    (∀ t ∈ ([1/2, 3/4] : List ℚ), ∀ a u, 0 < bowRisk t a u ∧ bowRisk t a u < 1) ∧
    (∀ a y, 0 < bowObserved (1/2) a y) ∧
    bowObserved (1/2) = bowObserved (3/4) ∧
    bowATE (1/2) = 1/4 ∧ bowATE (3/4) = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht a u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> cases a <;> cases u <;> norm_num [bowRisk]
  · intro a y
    cases a <;> cases y <;> norm_num [bowObserved, bowRisk]
  · funext a y
    simp [bowObserved, bowRisk]
  all_goals norm_num [bowATE, bowRisk]

/-- Even on this two-model subclass no functional of the observed joint
table can recover the intervention contrast. -/
theorem bowNotIdentified :
    ¬ ∃ f : (Bool → Bool → ℚ) → ℚ,
      ∀ t ∈ ([1/2, 3/4] : List ℚ), f (bowObserved t) = bowATE t := by
  rintro ⟨f, hf⟩
  obtain ⟨_, _, same, low, high⟩ := bowPositiveWitness
  have h₁ := hf (1/2) (by simp)
  have h₂ := hf (3/4) (by simp)
  rw [same, low] at h₁
  rw [high] at h₂
  linarith

/-- Sharp range of effects among binary response-risk tables for the
fair latent type U with observed treatment A = U. The two observed
risks fix the diagonal; the two counterfactual risks may vary freely. -/
theorem bowSharpRange (effect : ℚ) :
    (∃ risk : Bool → Bool → ℚ,
      (∀ a u, 0 ≤ risk a u ∧ risk a u ≤ 1) ∧
      risk false false = 1/4 ∧ risk true true = 3/4 ∧
      effect = ((risk true false + risk true true) -
        (risk false false + risk false true)) / 2) ↔
      -(1/4) ≤ effect ∧ effect ≤ 3/4 := by
  constructor
  · rintro ⟨risk, valid, lo, hi, rfl⟩
    obtain ⟨h₁,h₂⟩ := valid true false
    obtain ⟨h₃,h₄⟩ := valid false true
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    refine ⟨bowRisk (effect + 1/4), ?_, ?_, ?_, ?_⟩
    · intro a u
      cases a <;> cases u <;> norm_num [bowRisk] <;> constructor <;> linarith
    · norm_num [bowRisk]
    · norm_num [bowRisk]
    · norm_num [bowRisk]
      ring

/-- Sharp effect bounds for arbitrary treated share and observed binary risks
in the bow witness. The missing risks belong to control and treated types. -/
theorem bowPopulationRange (p control treated effect : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∃ u v : ℝ, u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
      effect = (1-p)*(u-control) + p*(treated-v)) ↔
    effect ∈ Set.Icc (p*(treated-1)-(1-p)*control)
      (p*treated+(1-p)*(1-control)) := by
  let lower := p*(treated-1)-(1-p)*control
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) hu.1,
        mul_nonneg hp.1 (sub_nonneg.mpr hv.2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hu.2),
        mul_nonneg hp.1 hv.1]
  · rintro ⟨lo,hi⟩
    refine ⟨effect-lower, 1-(effect-lower), ?_, ?_, ?_⟩
    · dsimp [lower]; constructor <;> linarith
    · dsimp [lower]; constructor <;> linarith
    · dsimp [lower]; ring

/-- Binary forest equations for the hedge construction. Each nonroot sends
its bit to one successor. Each latent edge sends its bit to both endpoints.
A deviation from a structural equation (for instance, an intervention) is
recorded by its residual. Only these residuals contribute to root parity. -/
theorem forestRootParity {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (next : V → Option V) (left right : E → V) (noise : E → ZMod 2)
    (value residual : V → ZMod 2)
    (equations : ∀ v, value v =
      (∑ u, if next u = some v then value u else 0) +
      (∑ e, if left e = v then noise e else 0) +
      (∑ e, if right e = v then noise e else 0) + residual v) :
    (∑ v, if next v = none then value v else 0) = ∑ v, residual v := by
  classical
  have endpoint (f : E → V) :
      (∑ v, ∑ e, if f e = v then noise e else 0) = ∑ e, noise e := by
    rw [Finset.sum_comm]
    simp
  have incoming : (∑ v, ∑ u, if next u = some v then value u else 0) =
      ∑ u, if next u = none then 0 else value u := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    cases h : next u <;> simp [h]
  have total := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) (fun v _ => equations v)
  simp only [Finset.sum_add_distrib, incoming, endpoint] at total
  have split : (∑ v, value v) = (∑ v, if next v = none then 0 else value v) +
      (∑ v, if next v = none then value v else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : next v = none <;> simp [h]
  have twice : (∑ e, noise e) + (∑ e, noise e) = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [split, add_assoc _ (∑ e, noise e) (∑ e, noise e), twice, add_zero] at total
  exact add_left_cancel total

/-- Hidden edge bits in a connected district generate every even-parity
vertex pattern. The path assumption is undirected connectivity to one vertex. -/
theorem districtNoiseSupport {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (left right : E → V) (root : V)
    (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ e, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)) v root)
    (bits : V → ZMod 2) (even : ∑ v, bits v = 0) :
    ∃ noise : E → ZMod 2, ∀ v, bits v =
      ∑ e, noise e * ((if left e = v then 1 else 0) - (if right e = v then 1 else 0)) := by
  classical
  let unit := fun (a v : V) => if a = v then (1 : ZMod 2) else 0
  let incidence := fun (e : E) (v : V) => unit (left e) v - unit (right e) v
  have transfer (a b : V) (path : Relation.ReflTransGen
      (fun a b => ∃ e, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)) a b) :
      ∃ z : E → ZMod 2, ∀ v, ∑ e, z e * incidence e v = unit a v - unit b v := by
    induction path with
    | refl => exact ⟨0,by simp⟩
    | @tail b c _ edge ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨e,orientation⟩ := edge
      rcases orientation with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · refine ⟨fun f => z f + (if f = e then 1 else 0), fun v => ?_⟩
        simp only [add_mul,Finset.sum_add_distrib,hz,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        dsimp [incidence]; rw [hl,hr]; ring
      · refine ⟨fun f => z f - (if f = e then 1 else 0), fun v => ?_⟩
        simp only [sub_mul,Finset.sum_sub_distrib,hz,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        dsimp [incidence]; rw [hl,hr]; ring
  choose z hz using fun a => transfer a root (connected a)
  refine ⟨fun e => ∑ a, bits a * z a e,fun v => ?_⟩
  change bits v = ∑ e, (∑ a, bits a * z a e) * incidence e v
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hz,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,even,zero_mul,sub_zero]
  simp [unit,mul_ite]

/-- A proposed observation satisfies the binary structural equations for
some hidden edge assignment exactly when the observed root parity is even. -/
theorem forestObservationSupport {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (next : V → Option V) (left right : E → V) (root : V)
    (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ e, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)) v root)
    (value : V → ZMod 2) :
    (∃ noise : E → ZMod 2, ∀ v, value v = (∑ u, if next u = some v then value u else 0) +
      ∑ e, noise e * ((if left e = v then 1 else 0) - (if right e = v then 1 else 0))) ↔
      (∑ v, if next v = none then value v else 0) = 0 := by
  classical
  let incoming := fun v => ∑ u, if next u = some v then value u else 0
  let bits := fun v => value v - incoming v
  have parity := forestRootParity (E := Empty) next Empty.elim Empty.elim Empty.elim value bits
    (fun v => by simp [bits,incoming])
  constructor
  · rintro ⟨noise,fit⟩
    rw [parity]
    have disturbance (v) : bits v =
        ∑ e, noise e * ((if left e = v then 1 else 0) - (if right e = v then 1 else 0)) := by
      change value v - incoming v = _
      exact sub_eq_iff_eq_add.mpr ((fit v).trans (add_comm _ _))
    simp_rw [disturbance]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    simp
  · intro even
    obtain ⟨noise,fit⟩ := districtNoiseSupport left right root connected bits (parity.symm.trans even)
    refine ⟨noise,fun v => ?_⟩
    rw [← fit v]
    change value v = incoming v + (value v - incoming v)
    abel

/-- Evaluate the structural equations in topological order. -/
noncomputable def forestResponse {V : Type*} [Fintype V] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (ordered : ∀ u v, next u = some v → rank u < rank v)
    (bits : V → ZMod 2) (v : V) : ZMod 2 :=
  (∑ u, if h : next u = some v then forestResponse next rank ordered bits u else 0) + bits v
termination_by rank v
decreasing_by exact ordered _ _ h

/-- Topological evaluation is the unique simultaneous solution. -/
theorem forestSolution {V : Type*} [Fintype V] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (ordered : ∀ u v, next u = some v → rank u < rank v)
    (bits value : V → ZMod 2) :
    (∀ v, value v = (∑ u, if next u = some v then value u else 0) + bits v) ↔
      value = forestResponse next rank ordered bits := by
  constructor
  · intro equations
    funext v
    induction v using (measure rank).wf.induction with
    | h v ih =>
      rw [equations v, forestResponse]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases edge : next u = some v
      · simp [edge,ih u (ordered u v edge)]
      · simp [edge]
  · rintro rfl v
    conv_lhs => rw [forestResponse]
    simp

/-- With equally likely binary input vectors, all attainable outputs of
an additive map have the same probability. Translation pairs their fibers. -/
theorem additiveFiberCount {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (f : U →+ W) (a b : U) :
    Nat.card {u : U // f u = f a} = Nat.card {u : U // f u = f b} := by
  apply Nat.card_congr
  exact {
    toFun := fun u => ⟨u.val - a + b, by simp [u.property]⟩
    invFun := fun u => ⟨u.val - b + a, by simp [u.property]⟩
    left_inv := fun u => Subtype.ext (by simp)
    right_inv := fun u => Subtype.ext (by simp) }

/-- A finite additive model with uniform inputs assigns each supported
observation probability one divided by the size of the image. -/
theorem additiveObservationMass {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Fintype U] (f : U →+ W) (w : W) (hw : w ∈ Set.range f) :
    (Nat.card {u : U // f u = w} : ℚ) / Nat.card U = 1 / Nat.card (Set.range f) := by
  classical
  let obs := Set.rangeFactorization f
  obtain ⟨a,rfl⟩ := hw
  letI := Fintype.ofFinite (Set.range f)
  have fibers (b : Set.range f) :
      Fintype.card {u : U // obs u = b} = Nat.card {u : U // f u = f a} := by
    obtain ⟨b,⟨c,rfl⟩⟩ := b
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff))).trans
      (additiveFiberCount f c a)
  have count := Fintype.card_congr (Equiv.sigmaFiberEquiv obs).symm
  rw [Fintype.card_sigma] at count
  simp_rw [fibers] at count
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at count
  have mass : (Nat.card U : ℚ) = Nat.card (Set.range f) * (Nat.card {u : U // f u = f a} : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using count :
      Nat.card U = Nat.card (Set.range f) * Nat.card {u : U // f u = f a})
  haveI : Nonempty {u : U // f u = f a} := ⟨⟨a,rfl⟩⟩
  have pos : (0 : ℚ) < Nat.card {u : U // f u = f a} := by exact_mod_cast Nat.card_pos
  rw [mass]
  field_simp <;> ring

/-- The observation map from hidden edge bits through the directed forest. -/
noncomputable def forestObservation {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (ordered : ∀ u v, next u = some v → rank u < rank v) (left right : E → V) :
    (E → ZMod 2) →+ (V → ZMod 2) := by
  let bits := fun (z : E → ZMod 2) (v : V) =>
    ∑ e, z e * ((if left e = v then 1 else 0) - (if right e = v then 1 else 0))
  let obs := fun z => forestResponse next rank ordered (bits z)
  apply AddMonoidHom.mk' obs
  intro a b
  symm
  apply (forestSolution next rank ordered _ _).mp
  intro v
  have eqn (z) := (forestSolution next rank ordered (bits z) (obs z)).mpr rfl v
  change obs a v + obs b v = _
  rw [eqn a,eqn b]
  have addBits : bits (a+b) v = bits a v + bits b v := by
    simp [bits,add_mul,Finset.sum_add_distrib]
  rw [addBits]
  have distribute (u : V) : (if next u = some v then obs a u + obs b u else 0) =
      (if next u = some v then obs a u else 0) + (if next u = some v then obs b u else 0) := by
    split <;> simp
  simp only [Pi.add_apply, distribute, Finset.sum_add_distrib]
  abel

theorem forestObservationRange {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (ordered : ∀ u v, next u = some v → rank u < rank v) (left right : E → V)
    (root : V) (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ e, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)) v root) :
    Set.range (forestObservation next rank ordered left right) =
      {y | (∑ v, if next v = none then y v else 0) = 0} := by
  ext y
  rw [Set.mem_setOf_eq, ← forestObservationSupport next left right root connected y]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(forestSolution next rank ordered _ _).mpr rfl⟩
  · rintro ⟨z,h⟩
    exact ⟨z,((forestSolution next rank ordered _ _).mp h).symm⟩

/-- Complete the inner forest model with independent uniform observations on
the omitted vertices. Compare the probabilities on the full observation space. -/
theorem completedInnerObservation {U I W O : Type*}
    [AddCommGroup U] [AddCommGroup I] [AddCommGroup W] [AddCommGroup O]
    [Fintype U] [Fintype I] [Fintype O]
    (full : U →+ W × O) (inner : I →+ W)
    (support : ∀ y : W × O, y ∈ Set.range full ↔ y.1 ∈ Set.range inner) (y : W × O) :
    (Nat.card {u : U // full u = y} : ℚ) / Nat.card U =
      (Nat.card {z : I × O // (inner z.1,z.2) = y} : ℚ) / Nat.card (I × O) := by
  let completed : I × O →+ W × O := inner.prodMap (AddMonoidHom.id O)
  change _ = (Nat.card {z : I × O // completed z = y} : ℚ) / Nat.card (I × O)
  have same : Set.range full = Set.range completed := by
    ext w
    rw [support]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(z,w.2),Prod.ext hz rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.1,rfl⟩
  by_cases h : y ∈ Set.range full
  · rw [additiveObservationMass full y h, additiveObservationMass completed y (same ▸ h),same]
  · haveI : IsEmpty {u : U // full u = y} := ⟨fun u => h ⟨u.val,u.property⟩⟩
    have hc : y ∉ Set.range completed := same ▸ h
    haveI : IsEmpty {z : I × O // completed z = y} := ⟨fun z => hc ⟨z.val,z.property⟩⟩
    simp

/-- A finite directed forest with a connected hidden-edge graph. -/
structure BinaryDistrict (V E : Type*) where
  next : V → Option V
  rank : V → Nat
  ordered : ∀ u v, next u = some v → rank u < rank v
  left : E → V
  right : E → V
  base : V
  connected : ∀ v, Relation.ReflTransGen
    (fun a b => ∃ e, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)) v base

noncomputable def BinaryDistrict.observe {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (g : BinaryDistrict V E) := forestObservation g.next g.rank g.ordered g.left g.right

/-- When the larger and smaller forests have exactly the same roots,
the completed smaller model reproduces every full observation probability. -/
theorem sharedRootObservationLaw {I O E H : Type*} [Fintype I] [Fintype O] [Fintype E]
    [Fintype H] [DecidableEq I] [DecidableEq O]
    (big : BinaryDistrict (I ⊕ O) E) (small : BinaryDistrict I H)
    (innerRoots : ∀ i, big.next (.inl i) = none ↔ small.next i = none)
    (outer : ∀ o, big.next (.inr o) ≠ none)
    (y : (I → ZMod 2) × (O → ZMod 2)) :
    (Nat.card {z : E → ZMod 2 // ((fun i => big.observe z (.inl i)),
      fun o => big.observe z (.inr o)) = y} : ℚ) / Nat.card (E → ZMod 2) =
    (Nat.card {z : (H → ZMod 2) × (O → ZMod 2) // (small.observe z.1,z.2) = y} : ℚ) /
      Nat.card ((H → ZMod 2) × (O → ZMod 2)) := by
  classical
  let split : (E → ZMod 2) →+ (I → ZMod 2) × (O → ZMod 2) := {
    toFun := fun z => ((fun i => big.observe z (.inl i)),fun o => big.observe z (.inr o))
    map_zero' := by simp <;> exact ⟨rfl,rfl⟩
    map_add' := by intros; simp <;> exact ⟨rfl,rfl⟩ }
  apply completedInnerObservation split small.observe _ y
  intro w
  have join : w ∈ Set.range split ↔ Sum.elim w.1 w.2 ∈ Set.range big.observe := by
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,funext (fun v => by cases v <;> rfl)⟩
    · rintro ⟨z,h⟩
      exact ⟨z,Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun o => congrFun h (.inr o))⟩
  rw [join, BinaryDistrict.observe, BinaryDistrict.observe,
    forestObservationRange _ _ _ _ _ _ big.connected, forestObservationRange _ _ _ _ _ _ small.connected]
  simp [Fintype.sum_sum_type,innerRoots,outer]

/-- Fixing any nonempty set removes the observational parity restriction
on all other outcomes in a connected binary district. -/
theorem forestInterventionSupport {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (g : BinaryDistrict V E) (fixed : Set V) [DecidablePred (· ∈ fixed)]
    (nonempty : fixed.Nonempty) (assigned value : V → ZMod 2) :
    (∃ z : E → ZMod 2, ∀ v, value v = if v ∈ fixed then assigned v else
      (∑ u, if g.next u = some v then value u else 0) +
      ∑ e, z e * ((if g.left e = v then 1 else 0) - (if g.right e = v then 1 else 0))) ↔
    ∀ v ∈ fixed, value v = assigned v := by
  constructor
  · rintro ⟨z,fit⟩ v hv
    simpa [hv] using fit v
  · intro agrees
    obtain ⟨a,ha⟩ := nonempty
    let incoming := fun v => ∑ u, if g.next u = some v then value u else 0
    let required := fun v => value v - incoming v
    let bits := fun v => required v - (if a = v then ∑ u, required u else 0)
    have even : ∑ v, bits v = 0 := by simp [bits,Finset.sum_sub_distrib]
    obtain ⟨z,hz⟩ := districtNoiseSupport g.left g.right g.base g.connected bits even
    refine ⟨z,fun v => ?_⟩
    by_cases hv : v ∈ fixed
    · simpa [hv] using agrees v hv
    · have ne : a ≠ v := fun h => hv (h ▸ ha)
      rw [if_neg hv, ← hz v]
      change value v = incoming v + (required v - (if a = v then ∑ u, required u else 0))
      simp [ne,required]

/-- An intervention confined to outer vertices can separate the models on
the joint inner root outcomes alone, at any assigned intervention values. -/
theorem outerInterventionRootWitness {I O E H : Type*} [Fintype I] [Fintype O]
    [Fintype E] [Fintype H] [DecidableEq I] [DecidableEq O]
    (big : BinaryDistrict (I ⊕ O) E) (small : BinaryDistrict I H)
    (r : I) (root : small.next r = none)
    (fixed : Set (I ⊕ O)) [DecidablePred (· ∈ fixed)] (nonempty : fixed.Nonempty)
    (outside : ∀ i, Sum.inl i ∉ fixed) (assigned : (I ⊕ O) → ZMod 2) :
    (∃ value : (I ⊕ O) → ZMod 2, (∑ i, if small.next i = none then value (.inl i) else 0) = 1 ∧
      ∃ z : E → ZMod 2, ∀ v, value v = if v ∈ fixed then assigned v else
        (∑ u, if big.next u = some v then value u else 0) +
        ∑ e, z e * ((if big.left e = v then 1 else 0) - (if big.right e = v then 1 else 0))) ∧
    (∀ z : H → ZMod 2, (∑ i, if small.next i = none then small.observe z i else 0) = 0) := by
  constructor
  · let value : (I ⊕ O) → ZMod 2 := Sum.elim (fun i => if r = i then 1 else 0)
        (fun o => assigned (.inr o))
    refine ⟨value,?_,(forestInterventionSupport big fixed nonempty assigned value).mpr ?_⟩
    · have term (i : I) : (if small.next i = none then value (.inl i) else 0) =
          (if r = i then 1 else 0) := by
        by_cases h : r = i
        · subst i; simp [value,root]
        · simp [value,h]
      simp_rw [term]
      simp
    · intro v hv
      cases v with
      | inl i => exact (outside i hv).elim
      | inr o => rfl
  · intro z
    have mem : small.observe z ∈ Set.range small.observe := ⟨z,rfl⟩
    rw [BinaryDistrict.observe, forestObservationRange _ _ _ _ _ _ small.connected] at mem
    exact mem

/-- Route source bits along directed paths to queried outcomes in an
intervention-free subgraph. Shared path segments need only one binary
channel: incoming bits are added modulo two. -/
theorem routeParityToOutcomes {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) (rank : V → Nat)
    (ordered : ∀ u v, edge u v → rank u < rank v)
    (target : Set V) [DecidablePred (· ∈ target)]
    (reach : ∀ v, ∃ t ∈ target, Relation.ReflTransGen edge v t) :
    ∃ next : V → Option V, (∀ u v, next u = some v → edge u v) ∧
      (∀ v, next v = none ↔ v ∈ target) ∧
      ∀ source : V → ZMod 2, ∃ value : V → ZMod 2,
        (∀ v, value v = (∑ u, if next u = some v then value u else 0) + source v) ∧
        (∑ v, if v ∈ target then value v else 0) = ∑ v, source v := by
  classical
  have step (v : V) (h : v ∉ target) : ∃ u, edge v u := by
    obtain ⟨t,ht,path⟩ := reach v
    rcases path.cases_head with eq | ⟨u,first,_⟩
    · exact (h (eq ▸ ht)).elim
    · exact ⟨u,first⟩
  let next := fun v => if h : v ∈ target then none else some (step v h).choose
  have follows (u v : V) (hv : next u = some v) : edge u v := by
    by_cases h : u ∈ target
    · simp [next,h] at hv
    · have eq : (step u h).choose = v := by simpa [next,h] using hv
      exact eq ▸ (step u h).choose_spec
  have sinks (v : V) : next v = none ↔ v ∈ target := by
    by_cases h : v ∈ target <;> simp [next,h]
  refine ⟨next,follows,sinks,fun source => ?_⟩
  let order := fun u v h => ordered u v (follows u v h)
  let value := forestResponse next rank order source
  have eqs := (forestSolution next rank order source value).mpr rfl
  refine ⟨value,eqs,?_⟩
  have parity := forestRootParity (E := Empty) next Empty.elim Empty.elim Empty.elim value source
    (fun v => by simpa using eqs v)
  simpa only [sinks] using parity

private theorem routedFiber {A W R : Type*} (f : A → W) (route : W → R) (w : W) (r : R) [DecidableEq R] :
      Nat.card {a : A // (f a,route (f a)) = (w,r)} =
        if route w = r then Nat.card {a : A // f a = w} else 0 := by
  by_cases h : route w = r
  · rw [if_pos h]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun a =>
      ⟨fun eq => congrArg Prod.fst eq, fun eq => Prod.ext eq ((congrArg route eq).trans h)⟩
  · rw [if_neg h]
    haveI : IsEmpty {a : A // (f a,route (f a)) = (w,r)} := ⟨fun a => by
      obtain ⟨hw,hr⟩ := Prod.mk.inj a.property
      exact h ((congrArg route hw).symm.trans hr)⟩
    exact Nat.card_of_isEmpty

/-- Retaining the forest outcomes together with a deterministic routing
coordinate preserves equality of observation probabilities. The two maps
need only agree on the routing coordinate for observations in their support. -/
theorem augmentedObservationLaw {U I W R : Type*} [Fintype U] [Fintype I]
    (full : U → W) (inner : I → W) (route₁ route₂ : W → R)
    (law : ∀ w, (Nat.card {u : U // full u = w} : ℚ) / Nat.card U =
      (Nat.card {i : I // inner i = w} : ℚ) / Nat.card I)
    (agree : ∀ w ∈ Set.range full ∪ Set.range inner, route₁ w = route₂ w)
    (w : W) (r : R) :
    (Nat.card {u : U // (full u,route₁ (full u)) = (w,r)} : ℚ) / Nat.card U =
      (Nat.card {i : I // (inner i,route₂ (inner i)) = (w,r)} : ℚ) / Nat.card I := by
  classical
  rw [routedFiber full route₁ w r,routedFiber inner route₂ w r]
  by_cases present : w ∈ Set.range full ∪ Set.range inner
  · rw [agree w present]
    split
    · exact law w
    · simp
  · haveI : IsEmpty {u : U // full u = w} := ⟨fun u => present (Or.inl ⟨u.val,u.property⟩)⟩
    haveI : IsEmpty {i : I // inner i = w} := ⟨fun i => present (Or.inr ⟨i.val,i.property⟩)⟩
    simp

/-- Appendix adjustment DAG X → A, X → Y, A → Y. At a fixed treatment
level, its kernel selects mass p(x)q(a|x) in the observed arm. Standardizing
its conditional mean back to the baseline distribution recovers the mean
under intervention. Only positive-mass profiles require treatment support. -/
theorem backDoor {X : Type*} [Fintype X] (p q y : X → ℝ)
    (support : ∀ x, p x ≠ 0 → q x ≠ 0) :
    (∑ x, p x * ((p x*q x*y x)/(p x*q x))) = ∑ x, p x*y x := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x = 0
  · simp [h]
  · field_simp [h, support x h]

/-- A full even-parity support becomes the entire binary state space
when a designated parity coordinate receives an independent bit of full support. -/
theorem randomizedRootSupport {I Z : Type*} [Fintype I] [DecidableEq I]
    (roots : Finset I) (r : I) (hr : r ∈ roots) (obs : Z → I → ZMod 2)
    (support : Set.range obs = {w | ∑ i ∈ roots, w i = 0}) :
    Function.Surjective (fun zb : Z × ZMod 2 => fun i =>
      obs zb.1 i + if i = r then zb.2 else 0) := by
  intro w
  let bit := ∑ i ∈ roots, w i
  let even := fun i => w i - if i = r then bit else 0
  have zero : even ∈ Set.range obs := by
    rw [support]
    change (∑ i ∈ roots, (w i - if i = r then bit else 0)) = 0
    simp [Finset.sum_sub_distrib, hr, bit]
  obtain ⟨z, hz⟩ := zero
  refine ⟨(z, bit), ?_⟩
  funext i
  change obs z i + _ = _
  rw [hz]
  exact sub_add_cancel _ _

/-- Independent root flips attenuate a difference in odd-parity probabilities
by one minus twice the flip probability. -/
theorem rootFlipContrast (a b ε : ℝ) :
    (a*(1-ε)+(1-a)*ε) - (b*(1-ε)+(1-b)*ε) = (1-2*ε)*(a-b) := by ring

/-- Noise at every routed vertex gives a unique noise vector for every
desired output, conditional on the source. Its total parity is the only
change to the parity at the sinks. -/
theorem noisyForestChannel {V : Type*} [Fintype V] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (order : ∀ u v, next u = some v → rank u < rank v) (src : V → ZMod 2) :
    let run := fun noise : V → ZMod 2 =>
      forestResponse next rank order (fun v => src v + noise v)
    Function.Bijective run ∧ ∀ noise,
      (∑ v, if next v = none then run noise v else 0) = (∑ v, src v) + ∑ v, noise v := by
  intro run
  have equations (n : V → ZMod 2) := (forestSolution next rank order
    (fun v => src v + n v) (run n)).mpr rfl
  constructor
  · constructor
    · intro a b eq
      funext v
      have h := equations a v
      rw [eq] at h
      exact add_left_cancel (add_left_cancel (h.symm.trans (equations b v)))
    · intro w
      let n := fun v => w v - (∑ u, if next u = some v then w u else 0) - src v
      refine ⟨n, Eq.symm ((forestSolution next rank order _ w).mp ?_)⟩
      intro v
      dsimp [n]
      abel
  · intro n
    have h := forestRootParity (E := Empty) next Empty.elim Empty.elim Empty.elim
      (run n) (fun v => src v + n v) (fun v => by simpa using equations n v)
    simpa [Finset.sum_add_distrib] using h

/-- Passing two parity risks through the same finite sequence of independent
flips attenuates their difference by the product of the individual factors. -/
theorem independentParityContrast (rates : List ℝ) (a b : ℝ) :
    let flip := fun (p ε : ℝ) => p*(1-ε)+(1-p)*ε
    rates.foldl flip a - rates.foldl flip b =
      (rates.map (fun ε => 1-2*ε)).prod * (a-b) := by
  intro flip
  induction rates generalizing a b with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih]
    dsimp [flip]
    ring

/-- Apply a shared independent root flip and then a shared positive
conditional routing kernel. The two extended observational tables agree
entry by entry and every joint cell has strictly positive mass. -/
theorem randomizedDistrictJointLaw {I R : Type*} [Fintype I] [DecidableEq I]
    (roots : Finset I) (r : I) (hr : r ∈ roots)
    (P Q : (I → ZMod 2) → ℚ) (same : P = Q) (nonneg : ∀ w, 0 ≤ P w)
    (support : ∀ w, (∑ i ∈ roots, w i) = 0 → 0 < P w)
    (flip : ZMod 2 → ℚ) (flipPos : ∀ b, 0 < flip b)
    (route : (I → ZMod 2) → R → ℚ) (routePos : ∀ w t, 0 < route w t) :
    let joint := fun (p : (I → ZMod 2) → ℚ) w t =>
      (∑ b, flip b * p (fun i => w i - if i = r then b else 0)) * route w t
    joint P = joint Q ∧ ∀ w t, 0 < joint P w t := by
  intro joint
  refine ⟨congrArg joint same, ?_⟩
  intro w t
  apply mul_pos _ (routePos w t)
  apply Finset.sum_pos'
  · intro b _
    exact mul_nonneg (flipPos b).le (nonneg _)
  · let b := ∑ i ∈ roots, w i
    refine ⟨b, Finset.mem_univ _, mul_pos (flipPos b) (support _ ?_)⟩
    simp [Finset.sum_sub_distrib, hr, b]

/-- A bijective forest response transports the local noise distribution
to a normalized positive kernel conditional on each source vector. -/
theorem noisyForestConditionalLaw {V : Type*} [Fintype V] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (order : ∀ u v, next u = some v → rank u < rank v) (src : V → ZMod 2)
    (mass : (V → ZMod 2) → ℚ) (positive : ∀ n, 0 < mass n) (total : ∑ n, mass n = 1) :
    ∃ kernel : (V → ZMod 2) → ℚ, (∀ w, 0 < kernel w) ∧ (∑ w, kernel w = 1) ∧
      ∀ n, kernel (forestResponse next rank order (fun v => src v + n v)) = mass n := by
  classical
  let run := fun n : V → ZMod 2 => forestResponse next rank order (fun v => src v + n v)
  let e := Equiv.ofBijective run (noisyForestChannel next rank order src).1
  refine ⟨fun w => mass (e.symm w), fun _ => positive _, (e.symm.sum_comp mass).trans total, ?_⟩
  intro n
  change mass (e.symm (e n)) = mass n
  rw [e.symm_apply_apply]

/-- Adding a bit to a sink's own structural disturbance changes precisely
that coordinate of the solved forest, for every realization of the inputs. -/
theorem forestSinkLocalFlip {V : Type*} [Fintype V] [DecidableEq V]
    (next : V → Option V) (rank : V → Nat)
    (order : ∀ u v, next u = some v → rank u < rank v)
    (r : V) (sink : next r = none) (src : V → ZMod 2) (b : ZMod 2) :
    forestResponse next rank order (fun v => src v + if v = r then b else 0) =
      fun v => forestResponse next rank order src v + if v = r then b else 0 := by
  symm
  apply (forestSolution ..).mp
  intro v
  have inputs :
      (∑ u, if next u = some v then
        forestResponse next rank order src u + (if u = r then b else 0) else 0) =
      ∑ u, if next u = some v then forestResponse next rank order src u else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : u = r
    · simp [h,sink]
    · simp [h]
  rw [inputs, ← add_assoc, ← (forestSolution next rank order src _).mpr rfl v]

/-- Two coordinates on each observed vertex. The first follows the district
forest. The second follows the routing forest and may also read its own
vertex's first coordinate. Treatment fixes both coordinates. -/
theorem coupledForestIntervention {V : Type*} [Fintype V] [DecidableEq V]
    (district route : V → Option V) (rank : V → Nat)
    (dord : ∀ u v, district u = some v → rank u < rank v)
    (rord : ∀ u v, route u = some v → rank u < rank v)
    (treated : V → Bool) (assigned : V → ZMod 2 × ZMod 2)
    (bits noise : V → ZMod 2) (inject : V → ZMod 2 → ZMod 2) :
    ∃! w : V → ZMod 2 × ZMod 2, ∀ v, w v =
      if treated v then assigned v else
        ((∑ u, if district u = some v then (w u).1 else 0) + bits v,
         (∑ u, if route u = some v then (w u).2 else 0) + (inject v (w v).1 + noise v)) := by
  let cut := fun (f : V → Option V) u => (f u).filter (fun v => !treated v)
  have solve (f : V → Option V) (ord : ∀ u v, f u = some v → rank u < rank v)
      (a s : V → ZMod 2) : ∃! x : V → ZMod 2, ∀ v,
        x v = if treated v then a v else (∑ u, if f u = some v then x u else 0) + s v := by
    let q := fun v => if treated v then a v else s v
    have o : ∀ u v, cut f u = some v → rank u < rank v :=
      fun u v h => ord u v (Option.filter_eq_some.mp h).1
    have eqn (x : V → ZMod 2) (v : V) :
        (∑ u, if cut f u = some v then x u else 0) + q v =
        if treated v then a v else (∑ u, if f u = some v then x u else 0) + s v := by
      cases h : treated v <;> simp [cut, q, Option.filter_eq_some, h]
    refine ⟨forestResponse (cut f) rank o q, ?_, ?_⟩
    · intro v
      rw [← eqn]
      exact (forestSolution ..).mpr rfl v
    · intro x hx
      apply (forestSolution ..).mp
      intro v
      rw [eqn, hx v]
  obtain ⟨x,hx,ux⟩ := solve district dord (fun v => (assigned v).1) bits
  obtain ⟨y,hy,uy⟩ := solve route rord (fun v => (assigned v).2) (fun v => inject v (x v) + noise v)
  refine ⟨fun v => (x v,y v), ?_, ?_⟩
  · intro v
    by_cases h : treated v = true <;> simp only [h, if_true, if_false] <;> apply Prod.ext <;> first | simpa only [h, if_true, if_false] using hx v | simpa only [h, if_true, if_false] using hy v
  · intro w hw
    have first : (fun v => (w v).1) = x := ux _ (fun v => by
      have h := congrArg Prod.fst (hw v)
      by_cases t : treated v = true <;> simpa only [t, if_true, if_false] using h)
    have second : (fun v => (w v).2) = y := uy _ (fun v => by
      have h := congrArg Prod.snd (hw v)
      have point := congrFun first v
      by_cases t : treated v = true <;> simpa only [t, if_true, if_false, point] using h)
    funext v
    exact Prod.ext (congrFun first v) (congrFun second v)

/-- The joint probability of independent binary flips and its signed parity
moment. Positive flip and retention probabilities give full support. -/
theorem independentNoiseParity {V : Type*} [Fintype V] [DecidableEq V] (ε : V → ℚ)
    (rates : ∀ v, 0 < ε v ∧ ε v < 1) :
    let weight := fun v (b : ZMod 2) => if b = 0 then 1-ε v else ε v
    let mass := fun (n : V → ZMod 2) => ∏ v, weight v (n v)
    let sign := fun (b : ZMod 2) => if b = 0 then (1 : ℚ) else -1
    (∀ n, 0 < mass n) ∧ (∑ n, mass n = 1) ∧
      ∑ n, mass n * sign (∑ v, n v) = ∏ v, (1-2*ε v) := by
  classical
  intro weight mass sign
  have splitSum (f : ZMod 2 → ℚ) : ∑ b, f b = f 0 + f 1 := by
    change ∑ b : Fin 2, f b = _
    rw [Fin.sum_univ_two]
  have mulSign (b c : ZMod 2) : sign (b+c) = sign b * sign c := by
    have two : (2 : ZMod 2) = 0 := rfl
    fin_cases b <;> fin_cases c <;> norm_num [sign,two]
    exact two
  have factor (n : V → ZMod 2) (s : Finset V) :
      sign (∑ v ∈ s, n v) = ∏ v ∈ s, sign (n v) := by
    induction s using Finset.induction_on with
    | empty => simp [sign]
    | insert v s hv ih => simp [hv,mulSign,ih]
  refine ⟨fun n => Finset.prod_pos (fun v _ => ?_), ?_, ?_⟩
  · dsimp [weight]
    split <;> linarith [(rates v).1,(rates v).2]
  · change ∑ n : V → ZMod 2, ∏ v, weight v (n v) = 1
    rw [← Fintype.prod_sum]
    simp [splitSum,weight]
  · change ∑ n : V → ZMod 2, (∏ v, weight v (n v)) * sign (∑ v, n v) = _
    simp_rw [fun n => factor n Finset.univ, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v b => weight v b * sign b)]
    apply Finset.prod_congr rfl
    intro v _
    rw [splitSum]
    simp [sign,weight]
    ring

/-- Under a uniform hidden assignment, average the actual noisy outcome
indicator over all hidden states and independent noise. Only the initial
odd probability and the signed parity moment of the noise enter the result. -/
theorem routedOutcomeRisk {Z N : Type*} [Fintype Z] [Nonempty Z] [Fintype N]
    (root : Z → ZMod 2) (noise : N → ZMod 2) (output : Z → N → ZMod 2)
    (route : ∀ z n, output z n = root z + noise n)
    (mass : N → ℚ) (total : ∑ n, mass n = 1) :
    let risk := (Nat.card {z // root z = 1} : ℚ) / Fintype.card Z
    let bias := ∑ n, mass n * (if noise n = 0 then 1 else -1)
    (∑ z, ∑ n, mass n * (if output z n = 1 then 1 else 0)) / Fintype.card Z =
      (1 - (1-2*risk)*bias)/2 := by
  classical
  intro risk bias
  let ind := fun b : ZMod 2 => if b = 1 then (1 : ℚ) else 0
  let sign := fun b : ZMod 2 => if b = 0 then (1 : ℚ) else -1
  have identity : ∀ a b : ZMod 2, ind (a+b) = (1-(1-2*ind a)*sign b)/2 := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [ind,sign] <;> decide
  have avg (z : Z) : (∑ n, mass n * (if output z n = 1 then 1 else 0)) =
      (1-(1-2*ind (root z))*bias)/2 := by
    change (∑ n, mass n * ind (output z n)) = _
    simp_rw [route,identity]
    have term (n : N) : mass n * ((1-(1-2*ind (root z))*sign (noise n))/2) =
        (mass n - (1-2*ind (root z))*(mass n*sign (noise n)))/2 := by ring
    simp_rw [term]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,total]
  have count : ∑ z, ind (root z) = (Nat.card {z // root z = 1} : ℚ) := by
    simp [ind, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [avg]
  have term (z : Z) : (1-(1-2*ind (root z))*bias)/2 =
      (1-bias)/2 + bias*ind (root z) := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,count]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp [risk]
  field_simp [show (Fintype.card Z : ℚ) ≠ 0 by positivity]
  <;> ring

/-- One of four equiprobable draws flips the root. The independent
downstream noise may have any normalized finite distribution. -/
theorem quarterFlipRoutedRisk {Z N : Type*} [Fintype Z] [Nonempty Z] [Fintype N]
    (root : Z → ZMod 2) (noise : N → ZMod 2) (output : Z → Fin 4 × N → ZMod 2)
    (route : ∀ z j, output z j = root z + ((if j.1 = 0 then 1 else 0) + noise j.2))
    (mass : N → ℚ) (total : ∑ n, mass n = 1) :
    let risk := (Nat.card {z // root z = 1} : ℚ) / Fintype.card Z
    let bias := ∑ n, mass n * (if noise n = 0 then 1 else -1)
    (∑ z, ∑ j : Fin 4 × N, mass j.2 / 4 * (if output z j = 1 then 1 else 0)) /
      Fintype.card Z = (1-(1-2*risk)*bias/2)/2 := by
  intro risk bias
  let weight := fun j : Fin 4 × N => mass j.2 / 4
  let flip := fun j : Fin 4 × N => (if j.1 = 0 then 1 else 0) + noise j.2
  have norm : ∑ j, weight j = 1 := by
    simp [weight,Fintype.sum_prod_type,← Finset.sum_div,total]
  have moment : (∑ j, weight j * (if flip j = 0 then 1 else -1)) = bias/2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp [bias]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Fin.sum_univ_four, weight, flip]
    have cases : noise n = 0 ∨ noise n = 1 := by
      have all : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact all _
    rcases cases with h|h <;> simp [h, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by rfl] <;> ring
  have h := routedOutcomeRisk root flip output route weight norm
  dsimp only at h
  rw [moment] at h
  convert h using 1 <;> dsimp [risk] <;> ring

end CausalEconometrics.GraphIdentification
