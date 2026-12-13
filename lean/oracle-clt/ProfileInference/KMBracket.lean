import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

/-- At atoms the left and right levels must be controlled separately. -/
abbrev Curve := ℝ → Bool → ℝ
def Ordered (F : Curve) :=
  (∀ t, F t false ≤ F t true) ∧ (∀ x y : ℝ, x < y → F x true ≤ F y false)

def CloseAt (F J : Curve) (ε t : ℝ) := ∀ b, |J t b - F t b| ≤ ε

theorem sandwich {a b x y z ε : ℝ} (p : a ≤ x) (q : x ≤ b)
    (l : y ≤ z) (v : b-a ≤ ε/2) (u : |y-a| ≤ ε/2)
    {w : ℝ} (r : z ≤ w) (h : |w-b| ≤ ε/2) : |z-x| ≤ ε := by
  rw [abs_le] at u h ⊢
  constructor <;> linarith

theorem localControl {a b t x ε : ℝ} {F J : Curve} (i : Ordered F) (j : Ordered J)
    (e : 0 < ε) (u : F t false-F a false ≤ ε/2) (v : F b false-F t true ≤ ε/2)
    (l : CloseAt F J (ε/2) a) (m : CloseAt F J (ε/2) t) (r : CloseAt F J (ε/2) b)
    (hx : x ∈ Set.Ioo a b) : CloseAt F J ε x := by
  have range (H : Curve) (o : Ordered H) (c : Bool) :
      H x false ≤ H x c ∧ H x c ≤ H x true := by cases c <;> simp [o.1]
  intro c
  rcases lt_trichotomy x t with h|h|h
  · apply sandwich _ _ _ u (l false) _ (m false)
    all_goals linarith [range F i c, range J j c,i.1 a,j.1 a,
                       i.2 a x hx.1,j.2 a x hx.1,i.2 x t h,j.2 x t h]
  · subst x; exact (m c).trans (by linarith)
  apply sandwich _ _ _ v (m true) _ (r false)
  all_goals linarith [range F i c, range J j c,i.2 x b hx.2,j.2 x b hx.2,
                     i.2 t x h,j.2 t x h]

theorem brackets {F : Curve} (i : Ordered F) (τ : ℝ)
    (left : ∀ t, Tendsto (fun x => F x false) (𝓝[<] t) (𝓝 (F t false)))
    (right : ∀ t, Tendsto (fun x => F x false) (𝓝[>] t) (𝓝 (F t true)))
    {ε : ℝ} (e : 0 < ε) :
    ∃ s : Finset ℝ, ∀ J, Ordered J → (∀ t ∈ s, CloseAt F J (ε/2) t) →
      ∀ x ∈ Set.Icc 0 τ, CloseAt F J ε x := by
  have ends (t : ℝ) : ∃ a b : ℝ, a < t ∧ t < b ∧
      F t false-F a false ≤ ε/2 ∧ F b false-F t true ≤ ε/2 := by
    obtain ⟨a,ha,la⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin)
      ((left t).eventually_const_lt (show F t false-ε/2 < F t false by linarith))).exists
    obtain ⟨b,hb,lb⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin)
      ((right t).eventually_lt_const (show F t true < F t true+ε/2 by linarith))).exists
    exact ⟨a,b,ha,hb,by linarith,by linarith⟩
  choose a b p q u v using ends
  obtain ⟨s,h⟩ := (isCompact_Icc (a := 0) (b := τ)).elim_finite_subcover
    (fun t => Set.Ioo (a t) (b t)) (fun _ => isOpen_Ioo)
    (fun t _ => Set.mem_iUnion.mpr ⟨t,p t,q t⟩)
  refine ⟨s ∪ s.image a ∪ s.image b,?_⟩
  intro J j k x hx
  obtain ⟨t,ht,lt⟩ := Set.mem_iUnion₂.mp (h hx)
  apply localControl i j e (u t) (v t) (k _ ?_) (k _ ?_) (k _ ?_) lt
  all_goals simp [ht,mem_image_of_mem a ht,mem_image_of_mem b ht]

end
end CausalEconometrics.KM
