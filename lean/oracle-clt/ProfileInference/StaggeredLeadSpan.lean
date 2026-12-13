import ProfileInference.StaggeredLeadWeight

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
open Classical Projection
variable {I T G J : Type} (D : Schedule I T G J)

def offset (w : Option G → T → ℝ) (g : G) :=
  w (some g) (D.base g) - w none (D.base g)

def required (w : Option G → T → ℝ) (g : G) (t : T) :=
  w (some g) t - (D.offset w g + w none t)

def fill (w : Option G → T → ℝ) (b : G → T → J → ℝ) : Coeff I T G J :=
  (fun i => (D.group i).elim 0 (D.offset w), w none, D.required w, b)

variable [Fintype J]

def Spans (w : Option G → T → ℝ) :=
  ∃ b : G → T → J → ℝ, ∀ g t, D.active g t → ∀ i, D.group i = some g →
    ∑ j, D.x i t j * b g t j = D.required w g t

def Constants :=
  ∀ g t, D.active g t → ∃ v : J → ℝ, ∀ i, D.group i = some g →
    ∑ j, D.x i t j * v j = 1

theorem fillBefore (w : Option G → T → ℝ) (b : G → T → J → ℝ)
    (all : Bool) (i : I) (t : T) (h : ¬ D.post (i,t)) :
    D.reg all (D.fill w b) (i,t) = w (D.group i) t := by
  cases hi : D.group i with
  | none => rw [D.never all _ hi]; simp [fill, hi]
  | some g =>
    have off : ¬ D.active g t := fun a => h ⟨g,hi,a⟩
    by_cases e : t = D.base g
    · subst t
      rw [D.reference all _ hi]
      simp [fill,hi,offset]
    rw [D.before all _ hi ⟨off,e⟩]
    simp [fill,hi,required]

theorem fillAll (w : Option G → T → ℝ) (hw : D.Spans w) :
    ∃ p, D.reg true p = fun it => w (D.group it.1) it.2 := by
  obtain ⟨b,hb⟩ := hw
  refine ⟨D.fill w b, ?_⟩
  funext ⟨i,t⟩
  by_cases h : D.post (i,t)
  · obtain ⟨g,hi,a⟩ := h
    change D.group i = some g at hi
    change D.active g t at a
    rw [D.after _ hi a]
    simp [fill, hi, hb g t a i hi, required]
  exact D.fillBefore w b true i t h

theorem needSpan (neverUnit : ∃ o, D.group o = none) (w : Option G → T → ℝ)
    (hw : ∃ p, D.reg true p = fun it => w (D.group it.1) it.2) : D.Spans w := by
  obtain ⟨o,ho⟩ := neverUnit
  obtain ⟨p,hp⟩ := hw
  refine ⟨p.2.2.2, fun g t a i hi => ?_⟩
  have e (k : I) (s : T) : D.reg true p (k,s) = w (D.group k) s := congrFun hp (k,s)
  have r := e i (D.base g)
  have u := e i t
  have v := e o (D.base g)
  have z := e o t
  rw [D.reference true p hi, hi] at r
  rw [D.after p hi a, hi] at u
  rw [D.never true p ho, ho] at v z
  unfold required offset
  linarith

theorem allSpanned (h : D.Constants) (w : Option G → T → ℝ) : D.Spans w := by
  have ex (g : G) (t : T) : ∃ v : J → ℝ, D.active g t → ∀ i, D.group i = some g →
      ∑ j, D.x i t j * v j = 1 := by
    by_cases a : D.active g t
    · obtain ⟨v,hv⟩ := h g t a
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (a e).elim⟩
  choose v hv using ex
  refine ⟨fun g t j => v g t j * D.required w g t, fun g t a i hi => ?_⟩
  simp only [← mul_assoc, ← sum_mul, hv g t a i hi, one_mul]

variable [Fintype I] {g : G} {s : T}

omit [Fintype J] in
theorem weightOff (hs : D.Lead g s) {k : G} {t : T} (a : D.active k t) :
    D.weightAt g s (some k) t = 0 := by
  by_cases e : k = g
  · subst k
    have ne : t ≠ s := by rintro rfl; exact hs.1 a
    have nb : t ≠ D.base g := by rintro rfl; exact D.prior _ a
    simp [weightAt,ne,nb]
  simp [weightAt,signedShare,share,e]

theorem fillPre (hs : D.Lead g s) :
    ∃ p, D.reg false p = D.weights g s := by
  refine ⟨D.fill (D.weightAt g s) 0, ?_⟩
  funext ⟨i,t⟩
  by_cases h : D.post (i,t)
  · rw [D.masked, ite_eq_left h]
    obtain ⟨k,hi,a⟩ := h
    change 0 = D.weightAt g s (D.group i) t
    rw [show D.group i = some k from hi, D.weightOff hs a]
  exact D.fillBefore _ _ false i t h

variable [Fintype T]

theorem untreated (h : D.Covered) (hs : D.Lead g s) (y : I × T → ℝ) :
    D.estimate false g s y = D.did g s y := by
  rw [D.fittedLead h hs, (exactIff _ _).mpr (D.fillPre hs), D.weighted]

theorem leadIff (h : D.Covered) (hs : D.Lead g s) :
    (∀ y, D.estimate true g s y = D.estimate false g s y) ↔ D.Spans (D.weightAt g s) := by
  simp_rw [D.fittedLead h hs true, D.untreated h hs, ← D.weighted, exactIff]
  exact ⟨D.needSpan (D.inhabitedGroup h none) _, D.fillAll _⟩

end Schedule

end
end CausalEconometrics.Staggered
