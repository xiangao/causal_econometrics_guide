import CausalEconometricsLean.PCTable

open CausalEconometrics.Discovery.Propagation
abbrev Node := Fin 8

def mask (s : Finset Node) : Nat := ∑ i ∈ s, 2^i.val

def allSets := ((List.finRange 8).sublists.map List.toFinset)

def matrixBits (f : Node → Node → Bool) : String :=
  String.mk ((List.finRange 8).flatMap fun i =>
    (List.finRange 8).map fun j => if f i j then '1' else '0')

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected test table")
  let bits := (← IO.FS.readFile file).toList.toArray
  unless bits.size == 64*256 && bits.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "invalid oracle table")
  let ci : Test Node := fun i j s => bits[(i.val*8+j.val)*256 + mask s]! == '1'
  let table := lookup (saved ci allSets 5)
  let forced := classify table
  IO.println (matrixBits fun i j => (table i j).isNone)
  IO.println (matrixBits fun i j => decide ((i,j) ∈ forced))
