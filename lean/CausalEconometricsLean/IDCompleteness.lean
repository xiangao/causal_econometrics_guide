import CausalEconometricsLean.HedgeIntervention

namespace CausalEconometrics.GraphID

/-- A recovery function takes only the observed table and an assignment.
It must work for every model in the soundness theorem, independently of
the number, state space and child sets of its primitive disturbances. -/
def Recovers {K : Type} [Fintype K] (g : ADMG) (vs y x : List Nat)
    (F : ((Nat → K) → ℝ) → (Nat → K) → ℝ) : Prop :=
  ∀ (H U : Type) [Fintype H] [Fintype U] [DecidableEq H] (_ : U)
    (w : H → U → ℝ), (∀ j, ∑ u, w j u = 1) → (∀ j u, 0 ≤ w j u) →
  ∀ (f : Nat → (H → U) → (Nat → K) → ℝ) (child : H → Nat → Prop),
    (∀ h a b, child h a → child h b → a ≠ b →
      (a,b) ∈ g.bidirected ∨ (b,a) ∈ g.bidirected) →
    (∀ i ∈ vs, ∀ h h' a, (∀ j, child j i → h j = h' j) → f i h a = f i h' a) →
    (∀ h i j, i ≠ j → (j,i) ∉ g.directed → ∀ a k, f i h (Function.update a j k) = f i h a) →
    (∀ i ∈ vs, ∀ h a, ∑ k, f i h (Function.update a i k) = 1) →
    (∀ i ∈ vs, ∀ h a, 0 ≤ f i h a) →
    let law := fun (nodes : List Nat) (a : Nat → K) =>
      ∑ h : H → U, (∏ j, w j (h j)) * (nodes.map (fun i => f i h a)).prod
    (∀ a, 0 < law vs a) → ∀ z, F (law vs) z =
      sumCoordinates (without (without vs x) y) (law (without vs x)) z

theorem formulaRecovers {K : Type} [Fintype K] (g : ADMG) (vs y x : List Nat)
    (earlier : ∀ u v, (u,v) ∈ g.directed → u < v) (sorted : vs.Pairwise (· < ·))
    (untreated : y ⊆ without vs x) (e : Expr) (success : identifyQuery g vs y x = .ok e) :
    Recovers (K := K) g vs y x e.eval := by
  intro H U _ _ _ base w weights nonnegW f child shared depends locality norm nonnegF law pos z
  exact identifySound g vs base w weights nonnegW f child shared depends earlier locality norm
    nonnegF pos (law vs) (recursionRank vs x + 1) vs y x .joint e (fun _ hi => hi) sorted
    untreated (fun a => by rw [Expr.eval]) success z

theorem HedgeWitness.recovery {g : ADMG} {vs forest route y x : List Nat}
    (M : HedgeWitness g vs forest route)
    (earlier : ∀ u v, (u,v) ∈ g.directed → u < v)
    (F : ((Nat → PairedState) → ℝ) → (Nat → PairedState) → ℝ)
    (recover : Recovers g vs y x F) (pos : ∀ a, 0 < M.law vs a) (z : Nat → PairedState) :
    F (M.law vs) z =
      sumCoordinates (without (without vs x) y) (M.law (without vs x)) z := by
  classical
  obtain ⟨weights,positive,_,shared⟩ := witnessPrimitiveLaw g forest vs route M.root.val
  obtain ⟨depends,locality,norm,nonneg⟩ := M.kernelProperties earlier
  exact recover (WitnessPrimitive g forest vs route) (ZMod 2) 0 witnessPrimitiveWeight
    weights (fun j u => (positive j u).le) M.kernel (witnessPrimitiveChild M.root.val)
    shared (fun i _ => depends i) locality (fun i _ => norm i) (fun i _ => nonneg i) pos z

/-- Four states per observed vertex suffice for nonidentification.
The two witness models may have different numbers of primitive inputs. -/
theorem hedgePrecludesRecovery (g : ADMG) (vs y x big small : List Nat)
    (earlier : ∀ u v, (u,v) ∈ g.directed → u < v) (sorted : vs.Pairwise (· < ·))
    (inside : x ⊆ vs) (outcome : y ≠ []) (untreated : y ⊆ without vs x)
    (reported : identifyQuery g vs y x = .error (.hedge big small)) :
    ¬ ∃ F, Recovers (K := PairedState) g vs y x F := by
  rintro ⟨F,recover⟩
  obtain ⟨A,B,same,pos,diff⟩ :=
    reportedKernelWitnesses g vs y x big small earlier sorted inside outcome untreated reported
  have posB : ∀ a, 0 < B.law vs a := same ▸ pos
  obtain ⟨a,_,ne⟩ := diff (fun _ => (0,0))
  apply ne
  rw [← A.recovery earlier F recover pos a,← B.recovery earlier F recover posB a,same]

/-- Chapter 3, General ID Algorithm. A query is identifiable uniformly
over the finite positive models exactly when ID returns a formula. -/
theorem identifyQueryComplete (g : ADMG) (vs y x : List Nat)
    (earlier : ∀ u v, (u,v) ∈ g.directed → u < v) (sorted : vs.Pairwise (· < ·))
    (inside : x ⊆ vs) (outcome : y ≠ []) (untreated : y ⊆ without vs x) :
    (∃ e, identifyQuery g vs y x = .ok e) ↔
      ∀ (K : Type) [Fintype K], ∃ F, Recovers (K := K) g vs y x F := by
  constructor
  · rintro ⟨e,success⟩ K _
    exact ⟨e.eval,formulaRecovers g vs y x earlier sorted untreated e success⟩
  · intro recover
    cases result : identifyQuery g vs y x with
    | ok e => exact ⟨e,rfl⟩
    | error err =>
      exfalso
      cases err with
      | hedge big small =>
        exact hedgePrecludesRecovery g vs y x big small earlier sorted inside outcome untreated
          result (recover PairedState)
      | exhausted | missingDistrict =>
        exact identifyOnlyHedge g (recursionRank vs x + 1) vs y x .joint _
          (by intro a b h; cases h) inside (Nat.lt_succ_self _) result

end CausalEconometrics.GraphID
