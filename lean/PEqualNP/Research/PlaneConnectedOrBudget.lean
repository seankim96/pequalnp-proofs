import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases


/-! A chain of earlier pivot-false wire supports can already connect the two
OR parents. Such a gate cannot reduce the number of connected components. -/
namespace PEqualNP.Research.PlaneConnectedOrBudget.Core
abbrev Column := Nat → Bool
abbrev Gate := Bool × Nat × Nat
def wire (s : List Column) (i : Nat) := s.getD i (fun _ => false)
def mix (op : Bool) (x y : Column) : Column := fun r => if op then x r && y r else x r || y r
def newWire (s : List Column) (g : Gate) := mix g.1 (wire s g.2.1) (wire s g.2.2)
def step (s : List Column) (g : Gate) := s ++ [newWire s g]
variable {m : Nat} (flag : Fin m → Nat) (t : Nat)
def supp (x : Column) : Finset (Fin m) :=
  if x t then ∅ else Finset.univ.filter (fun i => x (flag i))
noncomputable def bridge (s : List Column) (g : Gate) : Bool :=
  @decide _ (Classical.propDecidable (∃ u ∈ supp flag t (wire s g.2.1),
    ∃ v ∈ supp flag t (wire s g.2.2), Relation.ReflTransGen
      (fun i j => ∃ w ∈ s, i ∈ supp flag t w ∧ j ∈ supp flag t w) u v))
noncomputable def charge (s : List Column) (g : Gate) : Nat :=
  if g.1 || newWire s g t || bridge flag t s g then 0 else 1
noncomputable def cost (s : List Column) (gs : List Gate) : Nat :=
  gs.foldr (fun g k s => charge flag t s g + k (step s g)) (fun _ => 0) s
private theorem cutOr (x y : Column) : supp flag t (mix false x y) ⊆ supp flag t x ∪ supp flag t y := by
  cases hx : x t <;> cases hy : y t <;>
    simp [supp,mix,hx,hy,Finset.subset_iff]
private theorem cutAnd (x y : Column) : supp flag t (mix true x y) ⊆ supp flag t (if x t then y else x) := by
  cases hx : x t <;> cases hy : y t <;>
    simp [supp,mix,hx,hy,Finset.subset_iff] <;> grind

private def Mono (c : Fin m → Nat) (S : Finset (Fin m)) :=
  ∃ a : Nat, ∀ i ∈ S, c i = a
private def Good (c : Fin m → Nat) (s : List Column) :=
  ∀ w ∈ s, Mono c (supp flag t w)
private def colors (c : Fin m → Nat) := Finset.univ.image c

private theorem Mono.sub {c : Fin m → Nat} {S T : Finset (Fin m)}
    (h : Mono c T) (sub : S ⊆ T) : Mono c S := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a, fun i hi => ha i (sub hi)⟩

private theorem wireMono {c : Fin m → Nat} {s : List Column}
    (h : Good flag t c s) (i : Nat) : Mono c (supp flag t (wire s i)) := by
  by_cases hi : i < s.length
  · exact h _ (by unfold wire; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  · have e : wire s i = (fun _ => false) := List.getD_eq_default _ _ (by omega)
    exact ⟨0, by simp [e,supp]⟩

private theorem advance {c : Fin m → Nat} {s : List Column}
    (h : Good flag t c s) (g : Gate) : ∃ d : Fin m → Nat,
    Good flag t d (step s g) ∧ (colors c).card ≤ (colors d).card + charge flag t s g := by
  classical
  have extend (d : Fin m → Nat) (old : Good flag t d s)
      (fresh : Mono d (supp flag t (newWire s g))) : Good flag t d (step s g) := by
    intro w hw
    rcases List.mem_append.mp hw with hm | hm
    · exact old w hm
    · simpa using (List.mem_singleton.mp hm ▸ fresh : Mono d (supp flag t w))
  obtain ⟨op,i,j⟩ := g
  have mx := wireMono flag t h i
  have my := wireMono flag t h j
  cases op
  · let v := newWire s (false,i,j)
    by_cases yes : v t = true
    · exact ⟨c, extend c h ⟨0, by simp [supp,show newWire s (false,i,j) t = true from yes]⟩, by omega⟩
    have sub := cutOr flag t (wire s i) (wire s j)
    obtain ⟨a,ha⟩ := mx
    obtain ⟨b,hb⟩ := my
    by_cases joined : bridge flag t s (false,i,j) = true
    · obtain ⟨u,hu,v',hv,path⟩ := @of_decide_eq_true _ (Classical.propDecidable _) joined
      have same : c u = c v' := by
        clear hv
        induction path with
        | refl => rfl
        | tail _ edge ih =>
          obtain ⟨w,hw,hi,hj⟩ := edge
          obtain ⟨k,hk⟩ := h w hw
          exact ih.trans ((hk _ hi).trans (hk _ hj).symm)
      have eq : a = b := (ha _ hu).symm.trans (same.trans (hb _ hv))
      refine ⟨c, extend c h ⟨b, ?_⟩, by omega⟩
      intro p hp
      rcases Finset.mem_union.mp (sub hp) with hx | hy
      · exact (ha p hx).trans eq
      · exact hb p hy
    · let f := fun k : Nat => if k = a then b else k
      let d := fun i => f (c i)
      have old : Good flag t d s := by
        intro w hw
        obtain ⟨k,hk⟩ := h w hw
        exact ⟨f k, fun i hi => congrArg f (hk i hi)⟩
      have fresh : Mono d (supp flag t v) := by
        refine ⟨b, ?_⟩
        intro p hp
        rcases Finset.mem_union.mp (sub hp) with hx | hy
        · simp [d,f,ha p hx]
        · simp [d,f,hb p hy]
      have cover : colors c ⊆ insert a (colors d) := by
        intro k hk
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
        by_cases eq : c p = a
        · simp [eq]
        · apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _, by simp [d,f,eq]⟩
      have one : charge flag t s (false,i,j) = 1 := by
        simp [charge,show newWire s (false,i,j) t = false from Bool.eq_false_iff.mpr yes,
              Bool.eq_false_iff.mpr joined]
      exact ⟨d,extend d old fresh,one ▸ (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)⟩
  · have hh := cutAnd flag t (wire s i) (wire s j)
    have par : Mono c (supp flag t (if wire s i t then wire s j else wire s i)) := by
      split <;> assumption
    exact ⟨c, extend c h (par.sub hh), by omega⟩

private theorem run (gs : List Gate) (s : List Column) (c : Fin m → Nat) (h : Good flag t c s) :
    ∃ d : Fin m → Nat, Good flag t d (gs.foldl step s) ∧
    (colors c).card ≤ (colors d).card + cost flag t s gs := by
  induction gs generalizing s c with
  | nil => exact ⟨c,h,by simp [cost]⟩
  | cons g gs ih =>
    obtain ⟨d,hd,hc⟩ := advance flag t h g
    obtain ⟨e,he,hn⟩ := ih (step s g) d hd
    exact ⟨e,he,by change (colors c).card ≤ (colors e).card + (charge flag t s g + cost flag t (step s g) gs); omega⟩

end PEqualNP.Research.PlaneConnectedOrBudget.Core
open PEqualNP.Research.PlaneConnectedOrBudget.Core in
theorem PEqualNP.Research.PlaneConnectedOrBudget : ∀ (m : Nat) (flag : Fin m → Nat) (t : Nat) (s : List Column) (gs : List Gate) (o : Nat),
    (∀ w ∈ s, (supp flag t w).card ≤ 1) →
    (∀ p : Fin m, wire (gs.foldl step s) o (flag p) = true) →
    wire (gs.foldl step s) o t = false →
    m ≤ 1 + cost flag t s gs := by
  intro m flag t s gs o hs hp hn
  let c := fun p : Fin m => p.val
  have start : Good flag t c s := by
    intro w hw
    by_cases nonempty : (supp flag t w).Nonempty
    · obtain ⟨i,hi⟩ := nonempty
      exact ⟨c i, fun j hj => congrArg c (Finset.card_le_one.mp (hs w hw) j hj i hi)⟩
    · exact ⟨0,fun i hi => False.elim (nonempty ⟨i,hi⟩)⟩
  obtain ⟨d,hd,le⟩ := run flag t gs s c start
  obtain ⟨k,hk⟩ := wireMono flag t hd o
  have all (i : Fin m) : d i = k := hk i (by simp [supp,hn,hp])
  have small : colors d ⊆ {k} := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    simp [all]
  have smallCard := Finset.card_le_card small
  have init : (colors c).card = m := by
    simp [colors,c,Finset.card_image_of_injective _ Fin.val_injective]
  simp only [Finset.card_singleton] at smallCard
  omega
