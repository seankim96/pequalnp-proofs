import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import PEqualNP.Defs.MetaComplexityLgpMono

set_option maxHeartbeats 400000

/-! At (14,162,2639), 44 positive anchors require distinct terms. For the first
39 anchors a singleton term would also accept a listed negative row. -/
theorem PEqualNP.Research.PlaneCase35Rank2639LiteralCost :
  let ps : List Nat := [67125250, 17596481028100, 16400, 17408, 17613660913668, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 2748779200528, 2748779200544, 67371010, 262176, 4295229504, 262400, 20345260605444, 2748913811968, 3298670149640, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 4303355968, 8389632, 8390656, 3298551662592, 3298551664640, 17630874304516, 33554688, 33558528, 52777698992129, 35186653798408, 29206381723649, 42331197800576, 3307208704002]
  let ns : List Nat := [3905166672450, 21440695386409, 52780853439620, 35184380522896, 17596688646345]
  let hit := fun (fs : List (Fin 46)) (x : Nat) => fs.all (fun j => x.testBit j.val)
  ∀ (k : Nat) (terms : Fin k → List (Fin 46)),
    (∀ x ∈ ps, ∃ i, hit (terms i) x = true) →
    (∀ n ∈ ns, ∀ i, hit (terms i) n = false) →
    83 ≤ ∑ i, (terms i).length := by
  intro ps ns hit k terms cover reject
  let row (i : Fin 44) := ps[i.val]'(show i.val < 44 from i.isLt)
  have member (i : Fin 44) : row i ∈ ps := List.getElem_mem ..
  let clashes (a b : Nat) := ns.any (fun n => let z := a &&& b; decide (z &&& n = z)) = true
  have pairs : ps.Pairwise clashes := by decide
  have collision (i j : Fin 44) (h : i ≠ j) : clashes (row i) (row j) := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact pairs.rel_getElem_of_lt i.isLt j.isLt hlt
    · simpa only [clashes, Nat.and_comm (row j) (row i)] using
        (show clashes (row j) (row i) from pairs.rel_getElem_of_lt j.isLt i.isLt hgt)
  choose tag good using fun i => cover (row i) (member i)
  have inj : Function.Injective tag := by
    intro i j eq
    by_contra distinct
    obtain ⟨n,hn,h⟩ := List.any_eq_true.mp (collision i j distinct)
    have bits := of_decide_eq_true h
    have hj := good j
    rw [← eq] at hj
    have bad : hit (terms (tag i)) n = true := by
      apply List.all_eq_true.mpr
      intro b hb
      have a := List.all_eq_true.mp (good i) b hb
      have c := List.all_eq_true.mp hj b hb
      have he := congrArg (fun x : Nat => x.testBit b.val) bits
      simpa only [Nat.testBit_and,a,c,Bool.true_and] using he
    simp [reject n hn] at bad
  have singles : ∀ b : Fin 46,
      (ns.any (fun n => n.testBit b.val) = true) ∨
      (∀ i : Fin 39, (row ⟨i.val,by omega⟩).testBit b.val = false) := by decide
  let cost := fun i : Fin 44 => if i.val < 39 then 2 else 1
  have charge (i : Fin 44) : cost i ≤ (terms (tag i)).length := by
    cases e : terms (tag i) with
    | nil =>
      have h := reject (ns.head!) (by decide) (tag i)
      simp [hit,e] at h
    | cons b bs =>
      by_cases hi : i.val < 39
      · cases bs with
        | nil =>
          rcases singles b with yes | no
          · obtain ⟨n,hn,hb⟩ := List.any_eq_true.mp yes
            have h := reject n hn (tag i)
            simp [hit,e,hb] at h
          · have h := good i
            have off := no ⟨i.val,hi⟩
            change (row i).testBit b.val = false at off
            simp [hit,e,off] at h
        | cons c cs => simp [cost,hi]
      · simp [cost,hi]
  have total : ∑ i, cost i = 83 := by decide
  rw [← total]
  calc ∑ i, cost i ≤ ∑ i, (terms (tag i)).length := Finset.sum_le_sum (fun i _ => charge i)
       _ = ∑ j ∈ Finset.univ.image tag, (terms j).length :=
         (Finset.sum_image (f := fun j => (terms j).length) (s := Finset.univ) (g := tag) inj.injOn).symm
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
