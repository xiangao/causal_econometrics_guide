import CausalEconometricsLean.PAGCore

open CausalEconometrics.LatentDiscovery.PAG

def mask {n : ℕ} (s : Finset (Fin n)) : ℕ := (List.finRange n).foldl (fun a i => if i ∈ s then a + 2^i.val else a) 0

def rows {n : ℕ} (f : RelB (Fin n)) := Array.ofFn fun i => Array.ofFn (f i)

def lookup {n : ℕ} (a : Array (Array Bool)) : RelB (Fin n) :=
  fun i j => (a.getD i.val #[]).getD j.val false

theorem memoEq {n : ℕ} (f : RelB (Fin n)) : lookup (rows f) = f := by
  funext i j
  simp [lookup,rows,Array.getD]

def cachedSearch {n : ℕ} (t : Tests (Fin n)) (e : RelB (Fin n)) :=
  (choices (unknown e t (List.finRange n)) e).filter fun h =>
    let marks := rows h
    let q := Code.mk e (lookup marks)
    ancestralCheck q && agrees q t

theorem cachedEq {n : ℕ} (t : Tests (Fin n)) (e : RelB (Fin n)) :
    cachedSearch t e = search e t (List.finRange n) := by
  simp only [cachedSearch,memoEq,search]

def writeMatrix {n : ℕ} (f : Fin n → Fin n → ℕ) : String :=
  String.join ((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => toString (f i j))

def run (n : ℕ) (bits : Array Char) : IO Unit := do
  unless bits.size == n*n*2^n && bits.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "invalid oracle table")
  let t : Tests (Fin n) := fun i j s => bits[(i.val*n+j.val)*2^n + mask s]! == '1'
  let adjacency := rows (bones t)
  let e : RelB (Fin n) := lookup adjacency
  let models := cachedSearch t e
  if models.isEmpty then throw (IO.userError "no compatible graph")
  IO.println (writeMatrix (mark e models))
  for h in models do
    IO.println (writeMatrix (fun i j => if !e i j then 0 else if h i j then 2 else 3))

def main (args : List String) : IO Unit := do
  let [count,file] := args | throw (IO.userError "expected number of nodes and table")
  let some n := count.toNat? | throw (IO.userError "expected an integer")
  run n (← IO.FS.readFile file).toList.toArray
