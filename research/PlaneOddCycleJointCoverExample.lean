import PEqualNP.Research.PlaneJointCoverOrBound

-- Five positive vertices, each supplied wire covering the ends of one cycle edge.
private def edge (i : Fin 5) (p : Nat) : Bool := decide (i.val = p ∨ (i.val + 1) % 5 = p)
private def cols := (List.finRange 5).map edge
private def points := List.range 5
private abbrev Col := Nat → Bool
private def dummy : Col := fun _ => false

private theorem dominated (f : List Col) (legal : ∀ w ∈ f, w ∈ dummy :: cols)
    (clean : f.all (fun w => w 5) = false) :
    ∃ i : Fin 5, ∀ p, f.all (fun w => w p) = true → edge i p = true := by
  cases f with
  | nil => simp at clean
  | cons w tail =>
    rcases List.mem_cons.mp (legal w (by simp)) with rfl | h
    · exact ⟨0, by simp [dummy]⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨i,fun p h => List.all_eq_true.mp h _ (by simp)⟩

private theorem noTwo (ds : List (List Col)) (short : ds.length ≤ 2)
    (legal : ∀ f ∈ ds, ∀ w ∈ f, w ∈ dummy :: cols)
    (clean : ∀ f ∈ ds, f.all (fun w => w 5) = false)
    (cover : ∀ p ∈ points, ds.any (fun f => f.all (fun w => w p)) = true) : False := by
  have extend (i : Nat) : ∃ j : Fin 5, ∀ p,
      (ds.getD i [dummy]).all (fun w => w p) = true → edge j p = true := by
    by_cases h : i < ds.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact dominated _ (legal _ (List.getElem_mem h)) (clean _ (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨0, by simp [dummy]⟩
  obtain ⟨i,hi⟩ := extend 0
  obtain ⟨j,hj⟩ := extend 1
  have gap : ∀ a b : Fin 5, ∃ p : Fin 5, edge a p.val = false ∧ edge b p.val = false := by decide
  obtain ⟨p,pi,pj⟩ := gap i j
  obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp (cover p.val (by simp [points]))
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hf
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · have := hi p.val (by simpa [List.getD_eq_getElem?_getD,hk] using hit)
    simp_all
  · have := hj p.val (by simpa [List.getD_eq_getElem?_getD,hk] using hit)
    simp_all

example (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ points, C.eval (cols.map (fun w => w p)) = true)
    (hn : C.eval (cols.map (fun w => w 5)) = false) :
    2 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply PEqualNP.Research.PlaneJointCoverOrBound cols points [5] 1 (by decide) _ _ C hm hp (by simpa)
  · intro n h
    obtain rfl := List.mem_singleton.mp h
    intro ⟨ds,len,legal,clean,cover⟩
    exact noTwo ds (by omega) legal (fun f hf => clean f hf _ (by simp)) cover
  · intro ⟨ds,len,legal,clean,cover⟩
    exact noTwo ds len legal (fun f hf => clean f hf _ (by simp)) cover

-- Every triple of distinct vertices contains two hit by a common wire.
example : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → ∃ i : Fin 5,
    (edge i a.val && edge i b.val) || (edge i b.val && edge i c.val) ||
      (edge i a.val && edge i c.val) := by decide

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 4]⟩], 6⟩

example : (∀ p : Fin 5, witness.eval (cols.map (fun w => w p.val)) = true) ∧
    witness.eval (cols.map (fun w => w 5)) = false := by decide
