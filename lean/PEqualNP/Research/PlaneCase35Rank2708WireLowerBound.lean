import PEqualNP.Defs.MetaComplexityLgpMono

/-! Case 35, OR ranks (14,171,2708). The positive/negative witnesses have
pairwise disjoint directional differences, so every projection preserving their
monotone separation must retain a distinct coordinate for each witness. -/
theorem PEqualNP.Research.PlaneCase35Rank2708WireLowerBound :
  let p : Fin 26 → BitVec 46 := fun i => (#[67371010, 38688260100, 3298670149640, 2097168, 4194336, 4303355968, 138412544, 8389632, 3298551662592, 35184405647360, 17408, 34816, 35184372158464, 2748779200544, 17592186306816, 2748913811968, 3298535932928, 2099200, 35184376287232, 8390656, 38482923753472, 35184405647360, 35185512947714, 274978570241, 25288784216192, 17592219599104] : Array (BitVec 46))[i.val]!
  let n : Fin 26 → BitVec 46 := fun i => (#[3303054508045, 3887132181576, 3298728870448, 3848477869096, 249561226, 3302993690652, 249561226, 3298728870448, 3298728870448, 38521614115936, 3848477869096, 3848397129746, 39032741957666, 3848484159544, 21440640844056, 3848475641352, 3848477869096, 3848397129746, 39032741957666, 3848397129746, 39032741957666, 39032741957666, 39032741957666, 249561226, 21440640844056, 3298728870448] : Array (BitVec 46))[i.val]!
  ∀ (s : BitVec 46) (f : BitVec 46 → Prop),
    (∀ x y, x &&& y = x → f x → f y) →
    (∀ i, f (p i &&& s) ∧ ¬ f (n i &&& s)) →
    26 ≤ (Finset.univ.filter (fun k : Fin 46 => s.getLsbD k.val)).card := by
  intro p n s f mono labels
  classical
  have disjoint : ∀ i j : Fin 26, i ≠ j →
      (p i &&& ~~~(n i)) &&& (p j &&& ~~~(n j)) = 0 := by decide
  have coord (i : Fin 26) : ∃ k : Fin 46,
      s.getLsbD k.val = true ∧ (p i &&& ~~~(n i)).getLsbD k.val = true := by
    by_contra missing
    apply (labels i).2
    apply mono _ _ _ (labels i).1
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have h := fun a b => missing ⟨⟨j,hj⟩, a,b⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_eq_getElem hj, BitVec.getElem_and] at *
    cases hp : (p i)[j] <;> cases hn : (n i)[j] <;> cases hs : s[j] <;> simp_all
  let wires := Finset.univ.filter (fun k : Fin 46 => s.getLsbD k.val)
  let pick (i : Fin 26) : ↥wires :=
    ⟨(coord i).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coord i).choose_spec.1⟩⟩
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    have e : (coord i).choose = (coord j).choose := congrArg Subtype.val eq
    have hi := (coord i).choose_spec.2
    have hj := (coord j).choose_spec.2
    rw [← e] at hj
    have bad := congrArg (fun x : BitVec 46 => x.getLsbD (coord i).choose.val) (disjoint i j ne)
    change ((_ &&& _ : BitVec 46).getLsbD _) = (0 : BitVec 46).getLsbD _ at bad
    rw [BitVec.getLsbD_and, hi, hj] at bad
    simp at bad
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective pick inj
