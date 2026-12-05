import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

/-- Read the one-clause-per-line DIMACS format emitted by the Case 35 encoder. -/
def main (args : List String) : IO UInt32 := do
  let [cnfPath, proofPath] := args | throw (IO.userError "expected CNF and LRAT paths")
  let lines := (← IO.FS.readFile cnfPath).splitOn "\n"
  let header :: rest := lines | throw (IO.userError "missing header")
  let ["p", "cnf", width, total] := header.splitOn " " | throw (IO.userError "invalid header")
  let some width := width.toNat? | throw (IO.userError "invalid width")
  let some total := total.toNat? | throw (IO.userError "invalid clause count")
  let mut clauses := #[]
  for line in rest do
    if line.isEmpty then continue
    let "0" :: fields := (line.splitOn " ").reverse | throw (IO.userError "unterminated clause")
    let mut clause : CNF.Clause Nat := .empty
    for lit in fields.reverse do
      let some val := lit.toInt? | throw (IO.userError "invalid literal")
      if val == 0 || val.natAbs > width then throw (IO.userError "literal out of bounds")
      clause := clause.add (val.natAbs-1) (val > 0)
    clauses := clauses.push clause
  if clauses.size != total then throw (IO.userError "wrong clause count")
  let proof ← IO.ofExcept (LRAT.parseLRATProof (← IO.FS.readBinFile proofPath))
  if LRAT.check proof ⟨clauses⟩ then
    IO.println s!"LRAT verified, {width} variables, {total} clauses"
    return 0
  throw (IO.userError "invalid LRAT certificate")
