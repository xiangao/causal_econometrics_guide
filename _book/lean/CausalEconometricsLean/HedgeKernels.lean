import CausalEconometricsLean.GraphID

namespace CausalEconometrics.GraphID

open GraphIdentification

abbrev PairedState := ZMod 2 × ZMod 2

/-- One of the two forests of a reported hedge, with the downstream
routing forest shared by the two constructions. -/
structure HedgeWitness (g : ADMG) (vs forest route : List Nat) where
  model : BinaryDistrict (DistrictVertex forest) (DistrictEdge g forest)
  onGraph : DistrictOnGraph model
  sub : forest ⊆ vs
  root : DistrictVertex forest
  sink : model.next root = none
  roots : List Nat
  inside : roots ⊆ forest
  routed : route ⊆ vs
  next : DistrictVertex route → Option (DistrictVertex route)
  follows : ∀ u v, next u = some v → (u.val,v.val) ∈ g.directed

namespace HedgeWitness
open scoped Classical

variable {g : ADMG} {vs forest route : List Nat}

abbrev Hidden (g : ADMG) (forest vs route : List Nat) :=
  WitnessPrimitive g forest vs route → ZMod 2

variable (M : HedgeWitness g vs forest route)

def incl (v : DistrictVertex forest) : DistrictVertex vs :=
  ⟨v.val, List.mem_toFinset.mpr (M.sub (List.mem_toFinset.mp v.property))⟩

/-- At vertices outside the district the first coordinate is a private fair bit. -/
noncomputable def first (i : Nat) (h : Hidden g forest vs route) (a : Nat → PairedState) : ZMod 2 :=
  if hv : i ∈ forest.toFinset then
    let v : DistrictVertex forest := ⟨i,hv⟩
    (∑ u, if M.model.next u = some v then (a u.val).1 else 0) +
      ((∑ e, h (.inl e) * ((if M.model.left e = v then 1 else 0) -
        (if M.model.right e = v then 1 else 0))) +
        if v = M.root then h (.inr (.inr (.inl ()))) else 0)
  else if hi : i ∈ vs.toFinset then h (.inr (.inl ⟨i,hi⟩)) else 0

noncomputable def second (i : Nat) (h : Hidden g forest vs route) (a : Nat → PairedState)
    (bit : ZMod 2) : ZMod 2 :=
  if hv : i ∈ route.toFinset then
    let v : DistrictVertex route := ⟨i,hv⟩
    (∑ u, if M.next u = some v then (a u.val).2 else 0) +
      ((if i ∈ M.roots then bit else 0) + h (.inr (.inr (.inr v))))
  else 0

/-- The second coordinate off the route has a fair conditional law.
This keeps the state space the same four points at every vertex. -/
noncomputable def kernel (i : Nat) (h : Hidden g forest vs route) (a : Nat → PairedState) : ℝ :=
  if (a i).1 = M.first i h a then
    if i ∈ route.toFinset then
      if (a i).2 = M.second i h a (a i).1 then 1 else 0
    else 1/2
  else 0

theorem reads (i : Nat) (h k : Hidden g forest vs route) (a b : Nat → PairedState)
    (hidden : ∀ j, witnessPrimitiveChild M.root.val j i → h j = k j)
    (parents : ∀ j, (j,i) ∈ g.directed → a j = b j) :
    M.first i h a = M.first i k b ∧ M.second i h a = M.second i k b := by
  constructor
  · unfold first
    split
    next hv =>
      let v : DistrictVertex forest := ⟨i,hv⟩
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg₂ (· + ·) ?_ ?_)
      · intro u _
        by_cases e : M.model.next u = some v
        · rw [parents u.val (M.onGraph.follows u v e)]
        · simp only [show M.model.next u ≠ some ⟨i,hv⟩ from e, if_false]
      · simp only [M.onGraph.left,M.onGraph.right]
        exact (districtPrimitiveLocality g forest).2 v (fun e => h (.inl e))
          (fun e => k (.inl e)) (fun e he => hidden (.inl e) he)
      · split
        next e => exact hidden _ (congrArg Subtype.val e.symm)
        · rfl
    · split
      · exact hidden _ rfl
      · rfl
  · funext bit
    unfold second
    split
    next hv =>
      let v : DistrictVertex route := ⟨i,hv⟩
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg₂ (· + ·) rfl (hidden _ rfl))
      intro u _
      by_cases e : M.next u = some v
      · rw [parents u.val (M.follows u v e)]
      · simp only [show M.next u ≠ some ⟨i,hv⟩ from e, if_false]
    · rfl

theorem kernelProperties (earlier : ∀ u v, (u,v) ∈ g.directed → u < v) :
    (∀ i h k a, (∀ j, witnessPrimitiveChild M.root.val j i → h j = k j) →
      M.kernel i h a = M.kernel i k a) ∧
    (∀ h i j, i ≠ j → (j,i) ∉ g.directed → ∀ a x,
      M.kernel i h (Function.update a j x) = M.kernel i h a) ∧
    (∀ i h a, ∑ x, M.kernel i h (Function.update a i x) = 1) ∧
    (∀ i h a, 0 ≤ M.kernel i h a) := by
  have fixed i h a j x (absent : (j,i) ∉ g.directed) :=
    M.reads i h h (Function.update a j x) a (fun _ _ => rfl) (fun u hu =>
      Function.update_of_ne (show u ≠ j from fun eq => absent (eq ▸ hu)) _ _)
  refine ⟨?_,?_,?_,?_⟩
  · intro i h k a same
    obtain ⟨one,two⟩ := M.reads i h k a a same (fun _ _ => rfl)
    simp only [kernel,one,two]
  · intro h i j ne absent a x
    obtain ⟨one,two⟩ := fixed i h a j x absent
    simp only [kernel,one,two,Function.update_of_ne ne]
  · intro i h a
    have no : (i,i) ∉ g.directed := fun e => (Nat.lt_irrefl i) (earlier i i e)
    by_cases hi : i ∈ route.toFinset
    · have norm := (pairedNodeKernelProperties g i (fun j => witnessPrimitiveChild M.root.val j i)
        (M.first i) (M.second i) no (M.reads i)).2.1 h a
      simpa only [kernel,hi,if_true,pairedNodeKernel,ite_and] using norm
    · rw [Fintype.sum_prod_type]
      simp only [kernel,hi,if_false,Function.update_self,fun x => (fixed i h a i x no).1]
      norm_num [ZMod.card]
  · intro i h a
    unfold kernel
    split_ifs <;> norm_num

noncomputable def padding (route nodes : List Nat) : ℝ :=
  (nodes.map (fun i => if i ∈ route.toFinset then (1 : ℝ) else 1/2)).prod

theorem paddingPositive (route nodes : List Nat) : 0 < padding route nodes := by
  induction nodes with
  | nil => simp [padding]
  | cons i rest ih =>
    unfold padding at *
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (by split <;> norm_num) ih

def Fits (i : Nat) (h : Hidden g forest vs route) (a : Nat → PairedState) : Prop :=
  (a i).1 = M.first i h a ∧ (i ∈ route.toFinset → (a i).2 = M.second i h a (a i).1)

theorem product (nodes : List Nat) (h : Hidden g forest vs route) (a : Nat → PairedState) :
    (nodes.map (fun i => M.kernel i h a)).prod =
      if ∀ i ∈ nodes, M.Fits i h a then padding route nodes else 0 := by
  induction nodes with
  | nil => simp [padding]
  | cons i rest ih =>
    have entry : M.kernel i h a =
        if M.Fits i h a then (if i ∈ route.toFinset then 1 else 1/2) else 0 := by
      by_cases hi : i ∈ route.toFinset <;> simp [kernel,Fits,hi,ite_and]
    rw [List.map_cons,List.prod_cons,entry,ih]
    by_cases hi : M.Fits i h a <;> by_cases hr : ∀ j ∈ rest, M.Fits j h a <;>
      simp [hi,hr,padding]

theorem rootBit {s : List Nat} (sub : M.roots ⊆ s) (a : Nat → PairedState)
    (v : DistrictVertex route) :
    rootInput M.roots (fun u : DistrictVertex s => (a u.val).1) v =
      if v.val ∈ M.roots then (a v.val).1 else 0 := by
  unfold rootInput
  by_cases mem : v.val ∈ M.roots
  · let u : DistrictVertex s := ⟨v.val,List.mem_toFinset.mpr (sub mem)⟩
    rw [Finset.sum_eq_single u]
    · simp [u,mem]
    · intro j _ ne
      exact if_neg fun both => ne (Subtype.ext both.2)
    · simp
  · rw [if_neg mem]
    apply Finset.sum_eq_zero
    intro u _
    exact if_neg (show ¬ (u.val ∈ M.roots ∧ u.val = v.val) from fun h => mem (h.2 ▸ h.1))

def bits (s : List Nat) (a : Nat → PairedState) (v : DistrictVertex s) := (a v.val).1
def routedBits (s : List Nat) (a : Nat → PairedState) (v : DistrictVertex s) := (a v.val).2

/-- The product of the ID factors at fixed disturbances selects precisely
the observations of the two forests. -/
theorem observationProduct (rank : DistrictVertex route → Nat)
    (order : ∀ u v, M.next u = some v → rank u < rank v)
    (h : Hidden g forest vs route) (a : Nat → PairedState) :
    let obs := fun v : DistrictVertex vs =>
      fullDistrictObservation M.model ((fun e => h (.inl e)), fun u => h (.inr (.inl u))) v +
        if v = M.incl M.root then h (.inr (.inr (.inl ()))) else 0
    (vs.map (fun i => M.kernel i h a)).prod =
      if bits vs a = obs ∧ routedBits route a = forestResponse M.next rank order
        (fun v => rootInput M.roots obs v + h (.inr (.inr (.inr v)))) then padding route vs else 0 := by
  intro obs
  rw [M.product]
  have sol := witnessObservationEquations M.model M.sub M.root M.sink M.roots M.next rank order
    (fun e => h (.inl e)) (fun u => h (.inr (.inl u))) (h (.inr (.inr (.inl ()))))
    (fun v => h (.inr (.inr (.inr v)))) (bits vs a) (routedBits route a)
  congr 1
  apply propext
  refine Iff.trans ?_ sol
  have one (v : DistrictVertex forest) := List.mem_toFinset.mp v.property
  have both : M.roots ⊆ vs := M.inside.trans M.sub
  constructor
  · intro fit
    refine ⟨fun v => ?_,fun v hv => ?_,fun v => ?_⟩
    · simpa only [first,dif_pos v.property] using (fit v.val (M.sub (one v))).1
    · simpa only [first,dif_neg hv,dif_pos v.property] using (fit v.val (List.mem_toFinset.mp v.property)).1
    · rw [show rootInput M.roots (bits vs a) v = _ from M.rootBit both a v]
      simpa only [second,dif_pos v.property] using
        (fit v.val (M.routed (List.mem_toFinset.mp v.property))).2 v.property
  · rintro ⟨district,pad,down⟩ i hi
    constructor
    · by_cases hv : i ∈ forest.toFinset
      · rw [first,dif_pos hv]
        exact district ⟨i,hv⟩
      · rw [first,dif_neg hv,dif_pos (List.mem_toFinset.mpr hi)]
        exact pad ⟨i,List.mem_toFinset.mpr hi⟩ hv
    · intro hv
      rw [second,dif_pos hv]
      have ht := down ⟨i,hv⟩
      rw [show rootInput M.roots (bits vs a) ⟨i,hv⟩ = _ from M.rootBit both a ⟨i,hv⟩] at ht
      exact ht

noncomputable def coin (b : ZMod 2) : ℚ := if b = 0 then 3/4 else 1/4

noncomputable def noiseMass {s : List Nat} (n : DistrictVertex s → ZMod 2) : ℚ :=
  ∏ v, coin (n v)

noncomputable def law (nodes : List Nat) (a : Nat → PairedState) : ℝ :=
  ∑ h : Hidden g forest vs route, (∏ j, witnessPrimitiveWeight j (h j)) *
    (nodes.map (fun i => M.kernel i h a)).prod

abbrev Input (g : ADMG) (forest vs : List Nat) :=
  (DistrictEdge g forest → ZMod 2) × (DistrictVertex vs → ZMod 2)

/-- Separate the uniform inputs from the two types of biased flips. -/
theorem primitiveMean (f : Input g forest vs → ZMod 2 → (DistrictVertex route → ZMod 2) → ℚ) :
    (∑ h : Hidden g forest vs route, (∏ j, witnessPrimitiveWeight j (h j)) *
      (f (fun e => h (.inl e), fun u => h (.inr (.inl u))) (h (.inr (.inr (.inl ()))))
        (fun v => h (.inr (.inr (.inr v)))) : ℝ)) =
    (((∑ z, ∑ b, coin b * ∑ n, noiseMass n * f z b n) / Nat.card (Input g forest vs) : ℚ) : ℝ) := by
  rw [witnessPrimitiveAverage (fun e p b n => (f (e,p) b n : ℝ))]
  rw [Fintype.sum_prod_type]
  simp only [Input,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,ZMod.card,
    Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [coin,noiseMass,Rat.cast_mul,Rat.cast_prod,apply_ite Rat.cast,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_pow,one_pow,div_eq_mul_inv,mul_inv_rev]
  push_cast
  simp only [one_mul, ← inv_pow]
  ring

private theorem channelMass (rank : DistrictVertex route → Nat)
    (order : ∀ u v, M.next u = some v → rank u < rank v)
    (w : DistrictVertex vs → ZMod 2) (t : DistrictVertex route → ZMod 2)
    (K : (DistrictVertex route → ZMod 2) → ℚ)
    (channel : ∀ n, K (forestResponse M.next rank order (fun u => rootInput M.roots w u + n u)) =
      noiseMass n) :
    (∑ n, noiseMass n * (if t = forestResponse M.next rank order
      (fun u => rootInput M.roots w u + n u) then 1 else 0)) = K t := by
  let run := fun n : DistrictVertex route → ZMod 2 =>
    forestResponse M.next rank order (fun u => rootInput M.roots w u + n u)
  have bij := (noisyForestChannel M.next rank order (rootInput M.roots w)).1
  obtain ⟨n,hn⟩ := bij.2 t
  rw [Finset.sum_eq_single n]
  · rw [← hn,channel,if_pos rfl,mul_one]
  · intro j _ ne
    have neq : t ≠ run j := fun e => ne (bij.1 (e.symm.trans hn.symm))
    rw [if_neg neq,mul_zero]
  · simp

noncomputable def joint (r : DistrictVertex vs)
    (K : (DistrictVertex vs → ZMod 2) → (DistrictVertex route → ZMod 2) → ℚ)
    (P : (DistrictVertex vs → ZMod 2) → ℚ)
    (w : DistrictVertex vs → ZMod 2) (t : DistrictVertex route → ZMod 2) : ℚ :=
  (∑ b, coin b * P (fun i => w i - if i = r then b else 0)) * K w t

private theorem regroup (rank : DistrictVertex route → Nat)
    (order : ∀ u v, M.next u = some v → rank u < rank v)
    (K : (DistrictVertex vs → ZMod 2) → (DistrictVertex route → ZMod 2) → ℚ)
    (channel : ∀ w n, K w (forestResponse M.next rank order (fun u => rootInput M.roots w u + n u)) =
      noiseMass n)
    (w : DistrictVertex vs → ZMod 2) (t : DistrictVertex route → ZMod 2) :
    let shift := fun (s : DistrictVertex vs → ZMod 2) (b : ZMod 2) (i : DistrictVertex vs) =>
      s i + if i = M.incl M.root then b else 0
    let response := fun s => ∑ b, coin b * ∑ n : DistrictVertex route → ZMod 2, noiseMass n *
      (if w = shift s b ∧ t = forestResponse M.next rank order
        (fun u => rootInput M.roots (shift s b) u + n u) then 1 else 0)
    (∑ z, response (fullDistrictObservation M.model z)) / Nat.card (Input g forest vs) =
      joint (M.incl M.root) K (districtCellMass M.model) w t := by
  intro shift response
  rw [districtObservationAverage M.model response]
  let back := fun b (i : DistrictVertex vs) => w i - if i = M.incl M.root then b else 0
  have eq (s b) : w = shift s b ↔ s = back b := by
    simp only [funext_iff,shift,back,eq_sub_iff_add_eq,eq_comm]
  have step (s b) : (∑ n : DistrictVertex route → ZMod 2, noiseMass n *
      (if w = shift s b ∧ t = forestResponse M.next rank order
        (fun u => rootInput M.roots (shift s b) u + n u) then 1 else 0)) =
      if s = back b then K w t else 0 := by
    by_cases h : s = back b
    · have hw := (eq s b).mpr h
      simp only [← hw,true_and,if_pos h]
      exact M.channelMass rank order w t (K w) (channel w)
    · simp [eq,h]
  simp only [response,step,Finset.mul_sum]
  rw [Finset.sum_comm,joint,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (back b)]
  · rw [if_pos rfl]
    dsimp [back]
    ring
  · intro j _ ne
    simp [ne]
  · simp

/-- The primitive ID law and the previously constructed positive table
agree, including the extra fair second coordinates outside the route. -/
theorem observationLaw (rank : DistrictVertex route → Nat)
    (order : ∀ u v, M.next u = some v → rank u < rank v)
    (K : (DistrictVertex vs → ZMod 2) → (DistrictVertex route → ZMod 2) → ℚ)
    (channel : ∀ w n, K w (forestResponse M.next rank order (fun u => rootInput M.roots w u + n u)) =
      noiseMass n) (a : Nat → PairedState) :
    M.law vs a = (joint (M.incl M.root) K (districtCellMass M.model)
      (bits vs a) (routedBits route a) : ℝ) * padding route vs := by
  let obs := fun (z : Input g forest vs) (b : ZMod 2) (v : DistrictVertex vs) =>
    fullDistrictObservation M.model z v + if v = M.incl M.root then b else 0
  let f := fun z b (n : DistrictVertex route → ZMod 2) =>
    if bits vs a = obs z b ∧ routedBits route a = forestResponse M.next rank order
      (fun v => rootInput M.roots (obs z b) v + n v) then (1 : ℚ) else 0
  rw [← M.regroup rank order K channel (bits vs a) (routedBits route a)]
  change M.law vs a =
    (((∑ z, ∑ b, coin b * ∑ n, noiseMass n * f z b n) / Nat.card (Input g forest vs) : ℚ) : ℝ) *
      padding route vs
  rw [← primitiveMean f,Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [M.observationProduct rank order,mul_assoc]
  simp only [f,obs,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul]

end HedgeWitness

end CausalEconometrics.GraphID
