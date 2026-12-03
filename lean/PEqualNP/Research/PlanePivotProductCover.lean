import PEqualNP.Defs.MetaComplexityLgpMono

/-! Finite certificates for the simultaneous clean-cover dynamic program. -/
namespace PEqualNP.Research.PlanePivotProductCover.Core
abbrev Col := Nat → Bool

private theorem chooseFactors (bank term : List Col) (rows : List Nat)
    (legal : ∀ w ∈ term, w ∈ bank)
    (clean : ∀ n ∈ rows, term.all (fun w => w n) = false) :
    ∃ picked : List Col, List.Forall₂ (fun n w => w ∈ bank ∧ w n = false) rows picked ∧
      ∀ w ∈ picked, w ∈ term := by
  induction rows with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons n ns ih =>
    obtain ⟨w, hw, hn⟩ := List.all_eq_false.mp (clean n (by simp))
    obtain ⟨tail, rel, sub⟩ := ih (fun m hm => clean m (List.mem_cons_of_mem n hm))
    exact ⟨w :: tail, .cons ⟨legal w hw, by simpa using hn⟩ rel, by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact hw
      · exact sub v h⟩

private theorem unpack {bank : List Col} {rows : List Nat} {term : List Col}
    (rel : List.Forall₂ (fun n w => w ∈ bank ∧ w n = false) rows term) :
    (∀ w ∈ term, w ∈ bank) ∧ (∀ n ∈ rows, term.all (fun w => w n) = false) := by
  induction rel with
  | nil => simp
  | cons h _ ih =>
    constructor
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | mem
      · exact h.1
      · exact ih.1 w mem
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | mem
      · simp [h.2]
      · simp [ih.2 n mem]

end PEqualNP.Research.PlanePivotProductCover.Core
open PEqualNP.Research.PlanePivotProductCover.Core in
theorem PEqualNP.Research.PlanePivotProductCover : ∀ (bank : List (Nat → Bool))
    (ps ns : List Nat) (k : Nat),
    (∃ ds : List (List (Nat → Bool)), ds.length ≤ k ∧
      (∀ f ∈ ds, (∀ w ∈ f, w ∈ bank) ∧ (∀ n ∈ ns, f.all (fun w => w n) = false)) ∧
      ∀ p ∈ ps, ds.any (fun f => f.all (fun w => w p)) = true) ↔
    (∃ ds : List (List (Nat → Bool)), ds.length ≤ k ∧
      (∀ f ∈ ds, List.Forall₂ (fun n w => w ∈ bank ∧ w n = false) ns f) ∧
      ∀ p ∈ ps, ds.any (fun f => f.all (fun w => w p)) = true) := by
  intro bank ps ns k
  constructor
  · rintro ⟨ds, bound, valid, hit⟩
    classical
    let pick (f : {t // t ∈ ds}) := Classical.choose
      (chooseFactors bank f.val ns (valid f.val f.property).1 (valid f.val f.property).2)
    have spec (f : {t // t ∈ ds}) := Classical.choose_spec
      (chooseFactors bank f.val ns (valid f.val f.property).1 (valid f.val f.property).2)
    refine ⟨ds.attach.map pick, by simpa using bound, ?_, ?_⟩
    · intro t ht
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
      exact (spec f).1
    · intro p hp
      obtain ⟨f, hf, yes⟩ := List.any_eq_true.mp (hit p hp)
      let u : {t // t ∈ ds} := ⟨f, hf⟩
      apply List.any_eq_true.mpr
      exact ⟨pick u, List.mem_map.mpr ⟨u, by simp, rfl⟩, List.all_eq_true.mpr
        (fun w hw => List.all_eq_true.mp yes w ((spec u).2 w hw))⟩
  · rintro ⟨ds, bound, valid, hit⟩
    exact ⟨ds, bound, fun f hf => unpack (valid f hf), hit⟩
