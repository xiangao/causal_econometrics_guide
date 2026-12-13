import ProfileInference.CountIndex

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

/-- Upweight a cluster in a cell. Its original count and outcome
total are m and s. The whole cell has size n and mean y. -/
theorem reweightedMean {n : ℝ} (hn : 0 < n) (y m s : ℝ) :
    HasDerivAt (fun r => (n*y+r*s)/(n+r*m)) ((s-m*y)/n) 0 := by
  have a := ((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add (n*y)
  have b := ((hasDerivAt_id' (0 : ℝ)).mul_const m).const_add n
  have h := a.div b (by simpa using hn.ne')
  simp only [one_mul,zero_mul,add_zero] at h
  convert h using 1
  field_simp

def logitSlope (p : ℝ) := 1 / (p*(1-p))

theorem logitDerivative {p : ℝ} (hp : 0 < p) (hl : p < 1) :
    HasDerivAt logit (logitSlope p) p := by
  have h : 0 < 1-p := by linarith
  have k := (hasDerivAt_id' p).div ((hasDerivAt_id' p).const_sub 1) h.ne'
  have e := k.log (div_pos hp h).ne'
  convert e using 1
  · rfl
  simp only [logitSlope,Pi.div_apply]
  field_simp
  ring

theorem logisticDerivative (z : ℝ) :
    HasDerivAt logistic (logistic z * (1-logistic z)) z := by
  have k := (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
    (show 1 + exp z ≠ 0 by positivity)
  convert k using 1
  · rfl
  unfold logistic
  field_simp

namespace Reference
variable {G T : Type} {C : Reference G T} {F : C.Fit}

def contrast (C : Reference G T) (L : Family) (link : ℝ → ℝ)
    (y : G × T → ℝ) (g : G) (t : T) :=
  y (g,t) - L.mean (C.absent (link ∘ y) g t)

theorem fittedContrast [Fintype G] [Fintype T] {L : Family} {n y : G × T → ℝ}
    (hn : ∀ k, 0 < n k) (h : F.Minimizes L n y)
    {link : ℝ → ℝ} (inv : ∀ z, link (L.mean z) = z) (g : G) (t : T) :
    F.margin L g t = C.contrast L link y g t := by
  have k := (fitsMeans hn).mp h
  have e : link ∘ y = F.index := funext fun j => by rw [Function.comp_apply,← k j,inv]
  rw [contrast,e,absentIndex,Fit.margin,k]

variable {L : Family} {link dlink dmean : ℝ → ℝ}
    {y : ℝ → G × T → ℝ} {v : G × T → ℝ}

def influence (C : Reference G T) (link dlink dmean : ℝ → ℝ) (m v : G × T → ℝ)
    (g : G) (t : T) :=
  v (g,t) - dmean (C.absent (link ∘ m) g t) * C.absent (fun k => dlink (m k) * v k) g t

theorem clusterDerivative (C : Reference G T)
    (dy : ∀ k, HasDerivAt (fun r => y r k) (v k) 0)
    (dl : ∀ k, HasDerivAt link (dlink (y 0 k)) (y 0 k))
    (dm : ∀ z, HasDerivAt L.mean (dmean z) z) (g : G) (t : T) :
    HasDerivAt (fun r => C.contrast L link (y r) g t)
      (C.influence link dlink dmean (y 0) v g t) 0 := by
  have e (k : G × T) := (dl k).comp 0 (dy k)
  have a := ((e (g,C.base g)).fun_add (e (C.never,t))).fun_sub (e (C.never,C.base g))
  exact (dy (g,t)).fun_sub ((dm _).comp 0 a)

theorem aggregateDerivative [Fintype G] [Fintype T] (C : Reference G T)
    (dy : ∀ k, HasDerivAt (fun r => y r k) (v k) 0)
    (dl : ∀ k, HasDerivAt link (dlink (y 0 k)) (y 0 k))
    (dm : ∀ z, HasDerivAt L.mean (dmean z) z) (w : G × T → ℝ) :
    HasDerivAt (fun r => ∑ k, w k * C.contrast L link (y r) k.1 k.2)
      (∑ k, w k * C.influence link dlink dmean (y 0) v k.1 k.2) 0 :=
  HasDerivAt.fun_sum fun k _ => (C.clusterDerivative dy dl dm k.1 k.2).const_mul _

end Reference

end
end CausalEconometrics.NonlinearDID
