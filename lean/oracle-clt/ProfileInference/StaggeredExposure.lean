import ProfileInference.StaggeredRank

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Design
variable {I T G J : Type} [Fintype I] (D : Design I T G J)

open Classical in
def members (g : G) : Finset I := univ.filter fun i => D.group i = some g

theorem inCohort {i : I} {g : G} : i ∈ D.members g ↔ D.group i = some g := by
  classical
  simp [members]

/-- One copy of each county in each selected cohort-period cell. -/
def rows (S : Finset D.Cell) : Finset (Σ _ : D.Cell, I) :=
  S.sigma fun k => D.members k.val.1

def panelIndex (u : Σ _ : D.Cell, I) : I × T := (u.2, u.1.val.2)

theorem noDuplicates (S : Finset D.Cell) :
    Set.InjOn D.panelIndex ↑(D.rows S) := by
  rintro ⟨⟨⟨g,t⟩,hg⟩,i⟩ hi ⟨⟨⟨l,s⟩,hl⟩,o⟩ ho e
  have h : D.group i = some g := D.inCohort.mp (mem_sigma.mp hi).2
  have k : D.group o = some l := D.inCohort.mp (mem_sigma.mp ho).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,t) = (o,s) from e)
  obtain rfl := Option.some.inj (h.symm.trans k)
  rfl

open Classical in
theorem covers (S : Finset D.Cell) (i : I) (t : T) :
    (i,t) ∈ (D.rows S).image D.panelIndex ↔
      ∃ k ∈ S, D.group i = some k.val.1 ∧ t = k.val.2 := by
  constructor
  · intro h
    obtain ⟨⟨k,o⟩,hk,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (o,k.val.2) = (i,t) from e)
    exact ⟨k, (mem_sigma.mp hk).1, D.inCohort.mp (mem_sigma.mp hk).2, rfl⟩
  · rintro ⟨k,hk,hi,rfl⟩
    exact mem_image.mpr ⟨⟨k,i⟩, mem_sigma.mpr ⟨hk,D.inCohort.mpr hi⟩,rfl⟩

def size (k : D.Cell) : ℝ := (D.members k.val.1).card

theorem rowCount (S : Finset D.Cell) :
    ((D.rows S).card : ℝ) = ∑ k ∈ S, D.size k := by
  simp [rows, card_sigma, size]

def weight (S : Finset D.Cell) (k : D.Cell) : ℝ :=
  D.size k / ∑ l ∈ S, D.size l

theorem normalized (S : Finset D.Cell) (hs : (D.rows S).Nonempty) :
    ∑ k ∈ S, D.weight S k = 1 := by
  have h : ((D.rows S).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  simp only [weight, ← sum_div, ← D.rowCount, div_self h]

def aggregate (S : Finset D.Cell) (β : D.Coef) (j : J) : ℝ :=
  ∑ k ∈ S, D.weight S k * β k j

/-- Equation 13 on a set of cells, including the overall case. -/
theorem unitPeriodMean (S : Finset D.Cell) (β : D.Coef) (j : J) :
    D.aggregate S β j =
      (∑ u ∈ D.rows S, β u.1 j) / (D.rows S).card := by
  rw [D.rowCount]
  unfold aggregate weight rows
  rw [sum_sigma, sum_div]
  apply sum_congr rfl
  intro k _
  simp only [sum_const, nsmul_eq_mul]
  unfold size
  ring

open Classical in
def exposure (S : Finset D.Cell) (entry : G → ℕ) (date : T → ℕ) (e : ℕ) :=
  S.filter fun k => date k.val.2 = entry k.val.1 + e

omit [Fintype I] in
theorem atExposure (S : Finset D.Cell) (entry : G → ℕ) (date : T → ℕ) (e : ℕ)
    (k : D.Cell) : k ∈ D.exposure S entry date e ↔
      k ∈ S ∧ date k.val.2 = entry k.val.1 + e := by
  simp [exposure]

omit [Fintype I] in
theorem oncePerCohort (S : Finset D.Cell) (entry : G → ℕ) (date : T → ℕ)
    (hd : Function.Injective date) (e : ℕ) :
    Set.InjOn (fun k : D.Cell => k.val.1) ↑(D.exposure S entry date e) := by
  intro k hk l hl same
  apply Subtype.ext
  refine Prod.ext same (hd ?_)
  rw [((D.atExposure S entry date e k).mp hk).2, ((D.atExposure S entry date e l).mp hl).2,
    show k.val.1 = l.val.1 from same]

theorem oncePerUnit (S : Finset D.Cell) (entry : G → ℕ) (date : T → ℕ)
    (hd : Function.Injective date) (e : ℕ) :
    Set.InjOn (fun u : Σ _ : D.Cell, I => u.2) ↑(D.rows (D.exposure S entry date e)) := by
  rintro ⟨k,i⟩ hk ⟨l,o⟩ hl (h : i = o)
  subst o
  obtain ⟨a,b⟩ := mem_sigma.mp hk
  obtain ⟨c,d⟩ := mem_sigma.mp hl
  have he : k.val.1 = l.val.1 := Option.some.inj ((D.inCohort.mp b).symm.trans (D.inCohort.mp d))
  obtain rfl := D.oncePerCohort S entry date hd e a c he
  rfl

end Design

end
end CausalEconometrics.Staggered
