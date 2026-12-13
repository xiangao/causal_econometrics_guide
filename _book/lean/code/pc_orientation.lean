import CausalEconometricsLean.PCCheck

open CausalEconometrics.Discovery.Propagation

/-- One row-major adjacency matrix per line. Entry i,j is i → j.
Only the skeleton and unshielded colliders enter the propagation algorithm. -/
def orient (n : ℕ) (bits : Array Char) : String :=
  let edge := fun i j : Fin n => bits[i.val*n+j.val]! == '1'
  let adj := fun i j => edge i j || edge j i
  let coll := fun i j k => i != k && !(adj i k) && edge i j && edge k j
  let forced := arrows adj coll
  String.mk ((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => if (i,j) ∈ forced then '1' else '0')

def main (args : List String) : IO Unit := do
  let [size,file] := args | throw (IO.userError "expected dimension and file")
  let some n := size.toNat? | throw (IO.userError "invalid dimension")
  for line in ← IO.FS.lines file do
    let bits := line.toList.toArray
    unless bits.size == n*n && bits.all (fun c => c == '0' || c == '1') do
      throw (IO.userError "invalid matrix")
    IO.println (orient n bits)
