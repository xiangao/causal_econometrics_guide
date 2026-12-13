import ProfileInference.GatesInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

/-- The two residuals use predictions at the natural treatment.
The first residual uses the shifted prediction from the next period. -/
structure Regression where
  base : ℝ
  early : ℝ
  late : ℝ

def regression (q₁ m₁ q₂ m₂ y : ℝ) : Regression := ⟨q₁,q₂-m₁,y-m₂⟩

structure Weight where
  first : ℝ
  path : ℝ

def cumulative (r₁ r₂ : ℝ) : Weight := ⟨r₁,r₁*r₂⟩

def correction (w : Weight) (m : Regression) := w.first*m.early + w.path*m.late

def score (w : Weight) (m : Regression) := m.base + correction w m

theorem eif (r₁ r₂ q₁ m₁ q₂ m₂ y : ℝ) :
    score (cumulative r₁ r₂) (regression q₁ m₁ q₂ m₂ y) =
      q₁ + (r₁*(q₂-m₁) + r₁*r₂*(y-m₂)) := rfl

/-- Rescaling an outcome from [0,1] acts on the entire uncentered row. -/
theorem rescale (a b r₁ r₂ q₁ m₁ q₂ m₂ y : ℝ) :
    score (cumulative r₁ r₂) (regression (a+b*q₁) (a+b*m₁) (a+b*q₂) (a+b*m₂) (a+b*y)) =
      a+b*score (cumulative r₁ r₂) (regression q₁ m₁ q₂ m₂ y) := by
  rw [eif,eif]
  ring

structure Truth where
  w : Weight
  m : Regression

def Truth.row (o : Truth) := score o.w o.m

/-- In the two-fold run each subject occurs once in each role. The
density ratios were cross-fitted before the outcome loop. -/
structure Fit where
  w : Weight
  train : Regression
  valid : Regression

namespace Fit
variable (f : Fit) (o : Truth)

def reported := f.valid.base
def row := score f.w f.valid
def targeting := correction f.w f.train
def gap := correction f.w f.valid - f.targeting
def transfer := f.valid.base - f.train.base
def dx := f.train.early - o.m.early
def dy := f.train.late - o.m.late
def dw := f.w.first - o.w.first
def dp := f.w.path - o.w.path
def balance := f.train.base - o.m.base + o.w.first*f.dx o + o.w.path*f.dy o
def noise := f.dw o*o.m.early + f.dp o*o.m.late
def error := f.reported + f.targeting - o.row

theorem split :
    f.error o = f.transfer + f.balance o + f.noise o + f.dw o*f.dx o + f.dp o*f.dy o := by
  unfold error reported targeting Truth.row score correction transfer balance noise dx dy dw dp
  ring

theorem validation : f.row - o.row = f.error o + f.gap := by
  unfold row error reported gap score
  ring

theorem plugin : f.reported - o.row = f.error o - f.targeting := by
  unfold error
  ring

end Fit

theorem meanGap (n : ℕ) (f : ℕ → Fit) :
    scoreMean n (fun i => (f i).row) - scoreMean n (fun i => (f i).reported) =
      scoreMean n (fun i => (f i).targeting) + scoreMean n (fun i => (f i).gap) := by
  simp only [Fit.row,Fit.reported,Fit.gap,score,scoreMean,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,add_div,sub_div]
  ring

end
end CausalEconometrics.LMTP
