import PEqualNP.Defs.ReadOnceFormula
import Mathlib.Data.Finset.Card

open PEqualNP.ReadOnceFormula

/-! A single rejected row and 18 accepted rows certify a lower bound on the
number of binary OR gates along some path. Leaves may repeat. -/

private noncomputable def orHeight : Formula 46 → Nat :=
  Formula.rec (fun _ => 0) (fun o _ _ l r => Op.rec (motive := fun _ => Nat) (max l r) (max l r + 1) o)

private def accepts (p : Fin 18 → BitVec 46) (t : Formula 46) : Finset (Fin 18) :=
  Finset.univ.filter fun i => t.eval (fun k => (p i).getLsbD k.val)

private theorem capacity (p : Fin 18 → BitVec 46) (n : BitVec 46)
    (single : ∀ k : Fin 46, n.getLsbD k.val = false → (accepts p (.leaf k)).card ≤ 1)
    (t : Formula 46) (hn : t.eval (fun k => n.getLsbD k.val) = false) :
    (accepts p t).card ≤ 2 ^ orHeight t := by
  induction t with
  | leaf k => exact single k hn
  | node op l r il ir =>
    have ll : 2 ^ orHeight l ≤ 2 ^ max (orHeight l) (orHeight r) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)
    have rr : 2 ^ orHeight r ≤ 2 ^ max (orHeight l) (orHeight r) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)
    cases op with
    | and =>
      have hl : accepts p (.node .and l r) ⊆ accepts p l := by
        intro i hi
        simpa [accepts] using (show l.eval _ = true from
          (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hi).2).1)
      have hr : accepts p (.node .and l r) ⊆ accepts p r := by
        intro i hi
        simpa [accepts] using (show r.eval _ = true from
          (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hi).2).2)
      cases h : l.eval (fun k => n.getLsbD k.val) with
      | false => exact (Finset.card_le_card hl).trans ((il h).trans ll)
      | true =>
        have hrn : r.eval (fun k => n.getLsbD k.val) = false := by simpa only [Formula.eval, h, Bool.true_and] using hn
        exact (Finset.card_le_card hr).trans ((ir hrn).trans rr)
    | or =>
      have hrs := Bool.or_eq_false_iff.mp hn
      have hu : accepts p (.node .or l r) = accepts p l ∪ accepts p r := by
        ext i
        simp [accepts, Formula.eval]
      rw [hu]
      change _ ≤ 2 ^ (max (orHeight l) (orHeight r) + 1)
      rw [Nat.pow_succ]
      have cl := (il hrs.1).trans ll
      have cr := (ir hrs.2).trans rr
      have cu := Finset.card_union_le (accepts p l) (accepts p r)
      omega

theorem PEqualNP.Research.PlaneCase35Rank3222OrDepth :
  let p : Fin 18 → BitVec 46 := fun i => (#[38688260100, 38482923751424, 35184380479488, 138412544, 35184374188032, 3298535932928, 2748913811968, 35184439459842, 20890721976576, 2748779200544, 11614195679233, 69632, 4295032896, 2748779200528, 3298670149640, 35184372123648, 4294983684, 2281710080] : Array (BitVec 46))[i.val]!
  let neg : BitVec 46 := 39037697198598
  let depth : PEqualNP.ReadOnceFormula.Formula 46 → Nat :=
    PEqualNP.ReadOnceFormula.Formula.rec (fun _ => 0)
      (fun o _ _ l r => PEqualNP.ReadOnceFormula.Op.rec (motive := fun _ => Nat) (max l r) (max l r + 1) o)
  ∀ t : PEqualNP.ReadOnceFormula.Formula 46,
    t.eval (fun k => neg.getLsbD k.val) = false →
    (∀ i, t.eval (fun k => (p i).getLsbD k.val) = true) → 5 ≤ depth t := by
  intro p neg depth t hn hp
  have single : ∀ k : Fin 46, neg.getLsbD k.val = false → (accepts p (.leaf k)).card ≤ 1 := by decide
  have c := capacity p neg single t hn
  have full : accepts p t = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i⟩
  rw [full] at c
  change 18 ≤ 2 ^ orHeight t at c
  change 5 ≤ orHeight t
  by_contra! small
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) (show orHeight t ≤ 4 by omega)
  omega
