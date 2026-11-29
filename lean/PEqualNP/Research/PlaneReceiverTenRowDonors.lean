import Mathlib.Data.Nat.Basic

/- On ten boundary inputs, each of the five guarded OR layouts has a unique donor.
An operand code is twice its wire index plus the guard-mask bit. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Research.PlaneReceiverTenRowDonors :
    let rows : List Nat := [16388, 65600, 131073, 262208, 524352, 8388672, 33554433, 940040, 23199820, 44105890]
    let gates : List (Bool × Nat × Nat) := [(false, 0, 1), (false, 3, 9), (true, 15, 27), (true, 17, 26), (true, 13, 26), (true, 13, 27), (false, 2, 6), (true, 1, 24), (true, 15, 32), (true, 25, 32), (true, 0, 17), (true, 0, 23), (true, 0, 25), (false, 17, 19), (false, 20, 24), (false, 39, 40), (true, 7, 41), (true, 3, 15), (false, 12, 42)]
    let inputs : List Nat := (List.range 26).map fun i =>
      rows.zipIdx.foldl (fun n r => n + (((r.1 >>> i) % 2) <<< r.2)) 0
    let wires := gates.foldl (fun (w : List Nat) g =>
      let a := w[g.2.1]!
      let b := w[g.2.2]!
      w ++ [if g.1 then a &&& b else a ||| b]) inputs
    let guard := wires[32]!
    let ports : List (Nat × Nat) := wires.zipIdx.flatMap fun p =>
      [(2 * p.2, p.1), (2 * p.2 + 1, p.1 &&& guard)]
    let donors : Nat → List (Nat × Nat) := fun (k : Nat) =>
      let target := wires[0]! ||| (wires[k]! &&& guard)
      let positive := target &&& 127
      let forbidden := (target ^^^ 1023) &&& 896
      let safe := ports.filter fun p => p.2 &&& forbidden == 0
      safe.flatMap fun (a : Nat × Nat) => safe.filterMap fun (b : Nat × Nat) =>
        if a.1 / 2 ≤ b.1 / 2 ∧ (a.2 ||| b.2) &&& positive = positive
        then some (a.1, b.1) else none
    ([14, 16, 18, 19, 23].map donors) =
      [[(0, 29)], [(0, 33)], [(0, 37)], [(0, 39)], [(0, 47)]] := by
  decide +kernel
