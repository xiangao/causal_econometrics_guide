import CausalEconometricsLean.HedgeKernels

namespace CausalEconometrics.GraphID

open GraphIdentification
open scoped Classical

def without (vs x : List Nat) := vs.filter fun i => !x.contains i

/-- Sum over free coordinates. On each summand all other coordinates
retain the starting assignment. -/
private theorem sumOnFiber {K : Type*} [Fintype K] (nodes : List Nat)
    (p q : (Nat → K) → ℝ) (z : Nat → K)
    (agree : ∀ a, (∀ i, i ∉ nodes → a i = z i) → p a = q a) :
    sumCoordinates nodes p z = sumCoordinates nodes q z := by
  induction nodes generalizing z with
  | nil => exact agree z (fun _ _ => rfl)
  | cons i is ih =>
    simp only [sumCoordinates]
    refine Finset.sum_congr rfl fun v _ => ih _ fun a ha => agree a ?_
    intro j hj
    obtain ⟨ne,out⟩ : j ≠ i ∧ j ∉ is := by simpa using hj
    exact (ha j out).trans (Function.update_of_ne ne _ _)

namespace HedgeWitness

variable {g : ADMG} {vs forest route : List Nat} (M : HedgeWitness g vs forest route)

noncomputable def routedOutcome (x : List Nat) (assigned : Nat → ZMod 2)
    (rank : DistrictVertex route → Nat) (order : ∀ u v, M.next u = some v → rank u < rank v)
    (e : DistrictEdge g forest → ZMod 2) (b : ZMod 2) (n : DistrictVertex route → ZMod 2) :=
  let changed := fun v => districtDoResponse M.model x assigned e v + if v = M.root then b else 0
  forestResponse M.next rank order (fun u => rootInput M.roots changed u + n u)

/-- Cutting the kernels at treated vertices gives the same routed
coordinates as solving the intervened structural equations. -/
theorem interventionSupport (x : List Nat) (free : M.root.val ∉ x)
    (untreated : route ⊆ without vs x)
    (rank : DistrictVertex route → Nat) (order : ∀ u v, M.next u = some v → rank u < rank v)
    (z a : Nat → PairedState) (fixed : ∀ i, i ∉ without vs x → a i = z i)
    (h : Hidden g forest vs route)
    (nz : ((without vs x).map (fun i => M.kernel i h a)).prod ≠ 0) :
    routedBits route a = M.routedOutcome x (fun i => (z i).1) rank order
      (fun e => h (.inl e)) (h (.inr (.inr (.inl ())))) (fun v => h (.inr (.inr (.inr v)))) := by
  have fit : ∀ i ∈ without vs x, M.Fits i h a := by
    by_contra bad
    exact nz ((M.product _ h a).trans (if_neg bad))
  have sol := witnessInterventionEquations M.model M.root M.sink M.roots x free M.next rank order
    (fun i => (z i).1) (fun e => h (.inl e)) (h (.inr (.inr (.inl ()))))
    (fun v => h (.inr (.inr (.inr v)))) (bits forest a) (routedBits route a)
  refine (sol.mp ?_).2
  constructor
  · intro v
    by_cases hv : v.val ∈ x
    · have eq := fixed v.val (by simp [without,hv])
      simp [Option.filter_eq_some,hv,bits,eq]
    · have mem := M.sub (List.mem_toFinset.mp v.property)
      have eq := (fit v.val (by simp [without,mem,hv])).1
      simpa [first,v.property,Option.filter_eq_some,hv,bits] using eq
  · intro v
    rw [show rootInput M.roots (bits forest a) v = _ from M.rootBit M.inside a v]
    simpa only [second,dif_pos v.property] using
      (fit v.val (untreated (List.mem_toFinset.mp v.property))).2 v.property

/-- Conditional on the primitive disturbances, the routed response is
fixed. The remaining factors sum to one, even off the route. -/
theorem interventionMean (earlier : ∀ u v, (u,v) ∈ g.directed → u < v)
    (sorted : vs.Pairwise (· < ·)) (x : List Nat) (free : M.root.val ∉ x)
    (untreated : route ⊆ without vs x)
    (rank : DistrictVertex route → Nat) (order : ∀ u v, M.next u = some v → rank u < rank v)
    (z : Nat → PairedState) (test : (DistrictVertex route → ZMod 2) → ℚ) :
    let nodes := without vs x
    let f := fun (p : Input g forest vs) b n =>
      test (M.routedOutcome x (fun i => (z i).1) rank order p.1 b n)
    sumCoordinates nodes (fun a => M.law nodes a * (test (routedBits route a) : ℝ)) z =
      (((∑ p, ∑ b, coin b * ∑ n, noiseMass n * f p b n) / Nat.card (Input g forest vs) : ℚ) : ℝ) := by
  intro nodes f
  let weight := fun h : Hidden g forest vs route => ∏ j, witnessPrimitiveWeight j (h j)
  let table := fun h (a : Nat → PairedState) =>
    (nodes.map (fun i => M.kernel i h a)).prod * (test (routedBits route a) : ℝ)
  have mix : (fun a => M.law nodes a * (test (routedBits route a) : ℝ)) =
      fun a => ∑ h, weight h * table h a := by
    funext a
    simp only [law,Finset.sum_mul,mul_assoc,weight,table]
  rw [mix,marginalLatentMixture,← primitiveMean f]
  refine Finset.sum_congr rfl fun h _ => congrArg (weight h * ·) ?_
  let out := M.routedOutcome x (fun i => (z i).1) rank order
    (fun e => h (.inl e)) (h (.inr (.inr (.inl ())))) (fun v => h (.inr (.inr (.inr v))))
  obtain ⟨_,locality,norm,_⟩ := M.kernelProperties earlier
  have total := orderedLocalMarginal nodes (sorted.filter _) (fun i => M.kernel i h)
    (fun i j lt => locality h i j lt.ne (fun e => Nat.lt_asymm lt (earlier _ _ e)))
    (fun i _ => norm i h) (fun _ => (test out : ℝ)) (fun _ _ _ _ => rfl) z
  refine (sumOnFiber nodes (table h) _ z ?_).trans total
  intro a fixed
  dsimp only [table]
  by_cases zero : (nodes.map (fun i => M.kernel i h a)).prod = 0
  · rw [zero,zero_mul,mul_zero]
  · have eq : routedBits route a = out := M.interventionSupport x free untreated rank order z a fixed h zero
    rw [eq,mul_comm]

private theorem discardPadding {E P : Type} [Fintype E] [Fintype P] [Nonempty P]
    (f : E → ℚ) :
    (∑ z : E × P, f z.1) / Nat.card (E × P) = (∑ e, f e) / Fintype.card E := by
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul]
  rw [mul_comm (Fintype.card E : ℚ),mul_div_mul_left _ _ (by positivity)]

private theorem quarterFlip {T : Type} [Fintype T] (f : ZMod 2 → T → ℚ) (mass : T → ℚ) :
    (∑ b, coin b * ∑ n, mass n * f b n) =
      ∑ j : Fin 4 × T, mass j.2 / 4 * f (if j.1 = 0 then 1 else 0) j.2 := by
  change (∑ b : Fin 2, coin b * ∑ n, mass n * f b n) = _
  rw [Fin.sum_univ_two,Fintype.sum_prod_type,Fin.sum_univ_four]
  have zero : coin (0 : Fin 2) = 3/4 := by norm_num [coin]
  have one : coin (1 : Fin 2) = 1/4 := by norm_num [coin]
  rw [zero,one]
  norm_num only [show (1 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide,if_true,if_false,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

noncomputable def oddOutcome (y : List Nat) (t : DistrictVertex route → ZMod 2) : ℚ :=
  if (∑ v, if v.val ∈ y then t v else 0) = 1 then 1 else 0

theorem interventionRisk (earlier : ∀ u v, (u,v) ∈ g.directed → u < v)
    (sorted : vs.Pairwise (· < ·)) (y x : List Nat) (free : M.root.val ∉ x)
    (untreated : route ⊆ without vs x)
    (rank : DistrictVertex route → Nat) (order : ∀ u v, M.next u = some v → rank u < rank v)
    (z : Nat → PairedState) :
    let nodes := without vs x
    sumCoordinates nodes (fun a => M.law nodes a * (oddOutcome y (routedBits route a) : ℝ)) z =
      (noisyQueryRisk M.roots y x M.model M.root M.next rank order (fun i => (z i).1) : ℝ) := by
  intro nodes
  rw [M.interventionMean earlier sorted x free untreated rank order z (oddOutcome y)]
  let f := fun e b n => oddOutcome y (M.routedOutcome x (fun i => (z i).1) rank order e b n)
  congr 1
  rw [discardPadding (P := DistrictVertex vs → ZMod 2) (fun e => ∑ b, coin b * ∑ n, noiseMass n * f e b n)]
  unfold noisyQueryRisk
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [quarterFlip (f e) noiseMass]
  have mass (n : DistrictVertex route → ZMod 2) : noiseMass n =
      ∏ v, if n v = 0 then (1-1/4 : ℚ) else 1/4 := by norm_num [noiseMass,coin]
  simp only [mass]
  rfl

end HedgeWitness

/-- An outcome statistic has the same expectation whenever the two
outcome marginals agree for the fixed intervention. -/
theorem equalOutcomeMeans {K : Type*} [Fintype K] (nodes y : List Nat) (nd : nodes.Nodup)
    (p q stat : (Nat → K) → ℝ) (z : Nat → K)
    (localStat : ∀ i, i ∉ y → ∀ a x, stat (Function.update a i x) = stat a)
    (same : ∀ a, (∀ i, i ∉ nodes → a i = z i) →
      sumCoordinates (without nodes y) p a = sumCoordinates (without nodes y) q a) :
    sumCoordinates nodes (fun a => p a * stat a) z =
      sumCoordinates nodes (fun a => q a * stat a) z := by
  let keep := nodes.filter fun i => y.contains i
  let gone := without nodes y
  have disjoint : (keep ++ gone).Nodup := by
    rw [List.nodup_append]
    refine ⟨nd.filter _,nd.filter _,?_⟩
    intro i hi hj
    have hi' := (List.mem_filter.mp hi).2
    have hj' := (List.mem_filter.mp hj).2
    simp at hi' hj'
    exact hj' hi'
  have perm : (keep ++ gone).Perm nodes := by
    apply (List.perm_ext_iff_of_nodup disjoint nd).2
    intro i
    by_cases h : i ∈ y <;> simp [keep,gone,without,h]
  have factor (f : (Nat → K) → ℝ) (xs : List Nat) (out : ∀ i ∈ xs, i ∉ y) (a : Nat → K) :
      sumCoordinates xs (fun b => f b * stat b) a = sumCoordinates xs f a * stat a := by
    induction xs generalizing a with
    | nil => rfl
    | cons i is ih =>
      simp only [sumCoordinates, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih (fun j hj => out j (List.mem_cons_of_mem i hj)),localStat i (out i (by simp))]
  have stage (f : (Nat → K) → ℝ) (xs : List Nat) (a : Nat → K) :
      sumCoordinates (xs ++ gone) (fun b => f b * stat b) a =
        sumCoordinates xs (fun b => sumCoordinates gone f b * stat b) a := by
    induction xs generalizing a with
    | nil => exact factor f gone (fun i hi => by simpa using (List.mem_filter.mp hi).2) a
    | cons i is ih => simp only [List.cons_append,sumCoordinates,ih]
  rw [← sumCoordinatesPerm perm disjoint,← sumCoordinatesPerm perm disjoint _ z,stage,stage]
  apply sumOnFiber
  intro a ha
  rw [same a (fun i hi => ha i (fun mem => hi (List.mem_filter.mp mem).1))]

open HedgeWitness

/-- For a reported hedge the ID kernels have an identical, strictly
positive joint law, yet the queried marginals differ at every treatment. -/
theorem reportedKernelWitnesses (g : ADMG) (vs y x big small : List Nat)
    (earlier : ∀ u v, (u,v) ∈ g.directed → u < v) (sorted : vs.Pairwise (· < ·))
    (inside : x ⊆ vs) (outcome : y ≠ []) (untreated : y ⊆ without vs x)
    (reported : identifyQuery g vs y x = .error (.hedge big small)) :
    let route := ancestors g (without vs x) y
    let nodes := without vs x
    ∃ (A : HedgeWitness g vs big route) (B : HedgeWitness g vs small route),
      A.law vs = B.law vs ∧ (∀ a, 0 < A.law vs a) ∧
      ∀ z : Nat → PairedState, ∃ a, (∀ i ∈ x, a i = z i) ∧
        sumCoordinates (without nodes y) (A.law nodes) a ≠
          sumCoordinates (without nodes y) (B.law nodes) a := by
  intro route nodes
  let fuel := recursionRank vs x + 1
  have enough : recursionRank vs x < fuel := Nat.lt_succ_self _
  have whole := (reportedOuterTreated g fuel vs y x .joint big small inside enough outcome untreated reported).1
  have nested := (reportedHedgeStage g fuel vs y x .joint inside enough big small reported).nested
  have within : route ⊆ nodes := by
    have eq := ancestorOrder g nodes y untreated
    change ancestors g nodes y ⊆ nodes
    rw [← eq]
    exact (fun _ h => (List.mem_filter.mp h).1)
  have sub : route ⊆ vs := within.trans (fun _ h => (List.mem_filter.mp h).1)
  obtain ⟨roots,r,a,b,outer,inner,next,order,K,co,ci,rs,ha,hb,_,free,sa,sb,edges,channel,eq,pos,_,no⟩ :=
    reportedPositiveNonrecovery g fuel vs y x .joint inside enough outcome untreated big small
      reported id earlier
  let A : HedgeWitness g vs big route :=
    ⟨outer,co,whole,a,sa,roots,rs.trans nested,sub,next,fun u v e => (edges u v e).1⟩
  let B : HedgeWitness g vs small route :=
    ⟨inner,ci,nested.trans whole,b,sb,roots,rs,sub,next,fun u v e => (edges u v e).1⟩
  have chan (w : DistrictVertex vs → ZMod 2) (n : DistrictVertex route → ZMod 2) :
      K w (forestResponse next (fun u => u.val) order (fun u => rootInput roots w u + n u)) =
        noiseMass n := by
    refine (channel w n).trans ?_
    simp only [noiseMass,coin,show (1 - 1/4 : ℚ) = 3/4 by norm_num]
    rfl
  have left (z) := A.observationLaw (fun u => u.val) order K chan z
  have right (z) := B.observationLaw (fun u => u.val) order K chan z
  have ra : A.incl A.root = r := Subtype.ext ha
  have rb : B.incl B.root = r := Subtype.ext hb
  have tables : joint r K (districtCellMass A.model) = joint r K (districtCellMass B.model) := eq
  refine ⟨A,B,?_,?_,?_⟩
  · funext z
    rw [left,right,ra,rb,tables]
  · intro z
    rw [left,ra]
    exact mul_pos (Rat.cast_pos.mpr (pos _ _)) (paddingPositive _ _)
  intro z
  apply Classical.byContradiction
  intro fail
  let stat := fun u : Nat → PairedState => (oddOutcome y (routedBits route u) : ℝ)
  have loc (i : Nat) (hi : i ∉ y) (u : Nat → PairedState) (c : PairedState) :
      stat (Function.update u i c) = stat u := by
    have parity : (∑ v : DistrictVertex route, if v.val ∈ y then (Function.update u i c v.val).2 else 0) =
        ∑ v : DistrictVertex route, if v.val ∈ y then (u v.val).2 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v.val = i
      · simp [h,hi]
      · rw [Function.update_of_ne h]
    simp only [stat,oddOutcome,routedBits,parity]
  have nd : nodes.Nodup := (sorted.imp (fun h => Nat.ne_of_lt h)).filter _
  have means := equalOutcomeMeans nodes y nd (A.law nodes) (B.law nodes) stat z loc
    (fun u fixed => Classical.byContradiction fun ne => fail ⟨u,
      fun i hi => fixed i (by simp [nodes,without,hi]),ne⟩)
  have fa : A.root.val ∉ x := ha.symm ▸ free
  have fb : B.root.val ∉ x := hb.symm ▸ free
  have risks := (A.interventionRisk earlier sorted y x fa within (fun u => u.val) order z).symm.trans
    (means.trans (B.interventionRisk earlier sorted y x fb within (fun u => u.val) order z))
  exact no (fun i => (z i).1) ⟨fun _ => noisyQueryRisk roots y x outer a next _ order
    (fun i => (z i).1), rfl, Rat.cast_injective (α := ℝ) risks⟩

end CausalEconometrics.GraphID
