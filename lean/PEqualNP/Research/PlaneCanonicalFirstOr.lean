import Mathlib.Data.List.GetD
namespace PEqualNP.Research.PlaneCanonicalFirstOr.Core
abbrev C := Nat → Bool
abbrev G := Bool × Nat × Nat
def wire (s : List C) (j : Nat) := s.getD j (fun _ => false)
def eval (s : List C) (g : G) : C := fun r =>
  if g.1 then wire s g.2.1 r && wire s g.2.2 r else wire s g.2.1 r || wire s g.2.2 r
def step (s : List C) (g : G) := s ++ [eval s g]
def better (a b : C) :=
  (∀ p : Fin 52, a p.val = true → b p.val = true) ∧
  (∀ j : Fin 468, b (52+j.val) = true → a (52+j.val) = true)
def meet (xs : List C) : C := fun row => xs.all (fun w => w row)
def envelope (s xs : List C) := s.filter (fun w =>
  (List.range 52).all (fun p => !(meet xs p) || w p))
def joinCol (x y : C) : C := fun row => x row || y row
private theorem reflB (a : C) : better a a := ⟨fun _ => id,fun _ => id⟩
private theorem snoc (s : List C) (x : C) (j : Nat) :
    wire (s ++ [x]) j = if j = s.length then x else wire s j := by
  by_cases h : j < s.length
  · rw [ite_eq_right (show j ≠ s.length by omega)]; exact List.getD_append _ _ _ _ h
  · rw [wire,List.getD_append_right _ _ _ _ (by omega)]
    by_cases e : j = s.length
    · simp [e]
    · rw [ite_eq_right e,wire,List.getD_eq_default _ _ (show [x].length ≤ j-s.length by simp; omega),
          List.getD_eq_default _ _ (show s.length ≤ j by omega)]
private theorem combine {a b c d : Bool} (op : Bool) (h : a = true → c = true)
    (k : b = true → d = true) :
    (if op then a && b else a || b) = true → (if op then c && d else c || d) = true := by
  cases op <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true,Bool.or_eq_true]
  · exact Or.imp h k
  · exact fun z => ⟨h z.1,k z.2⟩


private theorem memEnvelope (s xs : List C) (w : C) :
    w ∈ envelope s xs ↔ w ∈ s ∧ ∀ p < 52, meet xs p = true → w p = true := by
  simp [envelope, List.all_eq_true, Bool.or_eq_true]
  grind

private theorem member (s xs : List C) (sub : ∀ w ∈ xs, w ∈ s) :
    ∀ w ∈ xs, w ∈ envelope s xs := by
  intro w hw
  apply (memEnvelope _ _ _).2
  refine ⟨sub _ hw, ?_⟩
  intro p _ h
  exact (List.all_eq_true.mp h) w hw

private theorem improve (s xs : List C) (sub : ∀ w ∈ xs, w ∈ s) :
    better (meet xs) (meet (envelope s xs)) := by
  constructor
  · intro p hp
    apply List.all_eq_true.mpr
    intro w hw
    exact ((memEnvelope _ _ _).1 hw).2 p p.isLt hp
  · intro j hj
    apply List.all_eq_true.mpr
    intro w hw
    exact (List.all_eq_true.mp hj) w (member _ _ sub _ hw)

private theorem run (gs : List G) (s t : List C) (len : s.length = t.length)
    (good : ∀ i, better (wire s i) (wire t i)) :
    ∀ i, better (wire (gs.foldl step s) i) (wire (gs.foldl step t) i) := by
  induction gs generalizing s t with
  | nil => exact good
  | cons g gs ih =>
    apply ih (step s g) (step t g) (by simp [step,len])
    intro j
    simp only [step,snoc,← len]
    split
    · exact ⟨fun p => combine g.1 ((good _).1 p) ((good _).1 p),
              fun k => combine g.1 ((good _).2 k) ((good _).2 k)⟩
    · exact good j

end PEqualNP.Research.PlaneCanonicalFirstOr.Core
open PEqualNP.Research.PlaneCanonicalFirstOr.Core in
theorem PEqualNP.Research.PlaneCanonicalFirstOr : ∀ (s a b : List C) (gs : List G),
    a ≠ [] → b ≠ [] → (∀ w ∈ a, w ∈ s) → (∀ w ∈ b, w ∈ s) →
    let ca := envelope s a
    let cb := envelope s b
    ca ≠ [] ∧ cb ≠ [] ∧
    (∀ p : Fin 52, meet ca p.val = meet a p.val ∧ meet cb p.val = meet b p.val) ∧
    ∀ o, better (wire (gs.foldl step (s ++ [joinCol (meet a) (meet b)])) o)
      (wire (gs.foldl step (s ++ [joinCol (meet ca) (meet cb)])) o) := by

  intro s a b gs ha hb sa sb ca cb
  have ne (xs : List C) (hn : xs ≠ []) (sub : ∀ w ∈ xs, w ∈ s) : envelope s xs ≠ [] := by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil xs hn
    exact List.ne_nil_of_mem (member _ _ sub w hw)
  have eq (xs : List C) (sub : ∀ w ∈ xs, w ∈ s) (p : Fin 52) :
      meet (envelope s xs) p.val = meet xs p.val := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact List.all_eq_true.mpr (fun w hw => (List.all_eq_true.mp h) w (member _ _ sub _ hw))
    · exact (improve _ _ sub).1 p
  refine ⟨ne a ha sa,ne b hb sb,fun p => ⟨eq a sa p,eq b sb p⟩,?_⟩
  apply run gs _ _ (by simp)
  intro j
  simp only [snoc]
  split
  · exact ⟨fun p => Or.imp ((improve _ _ sa).1 p) ((improve _ _ sb).1 p) |> fun h => by
              simpa only [joinCol,Bool.or_eq_true] using h,
            fun j => Or.imp ((improve _ _ sa).2 j) ((improve _ _ sb).2 j) |> fun h => by
              simpa only [joinCol,Bool.or_eq_true] using h⟩
  · exact reflB _
