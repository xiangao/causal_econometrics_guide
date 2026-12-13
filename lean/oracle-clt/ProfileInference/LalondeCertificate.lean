import ProfileInference.EntropyExistence

namespace CausalEconometrics.Entropy.Lalonde

abbrev Col := Fin 9

structure Record where
  treated : Bool
  extra : ℕ
  feature : Col → ℕ

structure RankWitness where
  index : Col → ℕ
  factor : ℕ
  left : Col → Col → ℤ

def units (base : ℕ) (r : Record) := if r.treated then 0 else base + r.extra

def flag (r : Record) : ℕ := if r.treated then 1 else 0

def total (l : List Record) (f : Record → ℕ) := (l.map f).sum

def checkColumn (l : List Record) (base den : ℕ) (j : Col) : Bool :=
  (total l (fun r => r.feature j * units base r) * 185 ==
    total l (fun r => r.feature j * flag r) * den)

def selected (l : List Record) (b : RankWitness) (k : Col) : Record :=
  l[b.index k]?.getD ⟨false,0,0⟩

def checkRank (l : List Record) (group : Bool) (b : RankWitness) : Bool :=
  decide (0 < b.factor) &&
    (List.finRange 9).all fun k =>
      decide (b.index k < l.length) && ((selected l b k).treated == group) &&
      (List.finRange 9).all fun j =>
        ((List.ofFn fun i => b.left k i * ((selected l b i).feature j : ℤ)).sum ==
          if k = j then (b.factor : ℤ) else 0)

end CausalEconometrics.Entropy.Lalonde
