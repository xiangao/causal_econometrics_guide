import ProfileInference.SpatialTrim

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

def Separated (ε x : ℝ) := x ≠ ε ∧ x ≠ 1-ε

structure Fit.Converges (a : ℕ → Fit) (F : Fit) : Prop where
  cohort : Tendsto (fun n => (a n).cohort) atTop (𝓝 F.cohort)
  exposure : ∀ w, Tendsto (fun n => (a n).exposure w) atTop (𝓝 (F.exposure w))
  pred : ∀ w, Tendsto (fun n => (a n).pred w) atTop (𝓝 (F.pred w))

def Fit.Away (F : Fit) (ε : ℝ) :=
  Separated ε F.cohort ∧ ∀ w, Separated ε (F.exposure w)

theorem stableRule {x ε : ℝ} {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 x))
    (s : Separated ε x) : ∀ᶠ n in atTop, inside ε (a n) ↔ inside ε x := by
  rcases lt_or_gt_of_ne s.1 with lo|lo
  · filter_upwards [h.eventually_lt_const lo] with n hn
    simp [inside,not_lt.mpr lo.le,not_lt.mpr hn.le]
  rcases lt_or_gt_of_ne s.2 with hi|hi
  · filter_upwards [h.eventually_const_lt lo,h.eventually_lt_const hi] with n hn hm
    simp [inside,lo,hi,hn,hm]
  filter_upwards [h.eventually_const_lt hi] with n hn
  simp [inside,not_lt.mpr hi.le,not_lt.mpr hn.le]

variable {a : ℕ → Fit} {F : Fit}

theorem Fit.Converges.selection (h : Fit.Converges a F) {ε : ℝ} (s : F.Away ε) :
    ∀ᶠ n in atTop, (a n).retain ε = F.retain ε := by
  filter_upwards [stableRule h.cohort s.1,stableRule (h.exposure true) (s.2 true),
    stableRule (h.exposure false) (s.2 false)] with n p t c
  have e : (a n).keep ε ↔ F.keep ε := and_congr p (and_congr t c)
  unfold Fit.retain
  split_ifs <;> tauto

theorem Fit.Converges.joint (h : Fit.Converges a F) (w : Bool) :
    Tendsto (fun n => (a n).q w) atTop (𝓝 (F.q w)) := by
  cases w
  · exact (tendsto_const_nhds.sub h.cohort).mul (h.exposure false)
  exact h.cohort.mul (h.exposure true)

variable {I : Type}

theorem signalLimit (D : Cell I) (i : I) (h : Fit.Converges a F) (v : F.Valid) :
    Tendsto (fun n => D.signal (a n) i) atTop (𝓝 (D.signal F i)) := by
  have e (w : Bool) : Tendsto
      (fun n => (a n).pred w + D.flag w i / (a n).q w * (D.change i - (a n).pred w))
      atTop (𝓝 (F.pred w + D.flag w i / F.q w * (D.change i - F.pred w))) :=
    (h.pred w).add ((tendsto_const_nhds.div (h.joint w) (v w).ne').mul
      (tendsto_const_nhds.sub (h.pred w)))
  exact (e true).sub (e false)

end
end CausalEconometrics.Spatial
