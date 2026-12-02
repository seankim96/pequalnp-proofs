import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace PEqualNP.Research.PlaneCase35ThirdOrPacking.Core
abbrev Column := Nat → Bool
abbrev Gate := Bool × Nat × Nat
def wire (s : List Column) (i : Nat) := s.getD i (fun _ => false)
def mix (op : Bool) (x y : Column) : Column := fun r => if op then x r && y r else x r || y r
def newWire (s : List Column) (g : Gate) := mix g.1 (wire s g.2.1) (wire s g.2.2)
def step (s : List Column) (g : Gate) := s ++ [newWire s g]
def charge (t : Nat) (s : List Column) (g : Gate) := (!g.1 && !(newWire s g t)).toNat
def cost (t : Nat) (s : List Column) (gs : List Gate) : Nat :=
  (gs.foldl (fun z g => (step z.1 g,z.2 + charge t z.1 g)) (s,0)).2
variable {m : Nat} (flag : Fin m → Nat) (t : Nat)
private def supp (x : Column) : Finset (Fin m) :=
  if x t then ∅ else Finset.univ.filter (fun i => x (flag i))
private def Count (s : List Column) (q : Nat) : Prop :=
  ∀ W : Finset Nat, (W.biUnion (fun j => supp flag t (s.getD j (fun _ => false)))).card ≤ q + W.card

private theorem cutOr (x y : Column) : supp flag t (mix false x y) ⊆ supp flag t x ∪ supp flag t y := by
  cases hx : x t <;> cases hy : y t <;>
    simp [supp,mix,hx,hy,Finset.subset_iff]
private theorem cutAnd (x y : Column) : supp flag t (mix true x y) ⊆ supp flag t (if x t then y else x) := by
  cases hx : x t <;> cases hy : y t <;>
    simp [supp,mix,hx,hy,Finset.subset_iff] <;> grind

private theorem grow {s : List Column} {q c : Nat} (h : Count flag t s q) (v : Column)
    (parents : Finset Nat) (bound : parents.card ≤ c+1)
    (sub : supp flag t v ⊆ parents.biUnion (fun j => supp flag t (s.getD j (fun _ => false)))) : Count flag t (s ++ [v]) (q+c) := by
  intro W
  by_cases incl : s.length ∈ W
  · let U := W.erase s.length ∪ parents
    have hs : W.biUnion (fun j => supp flag t ((s ++ [v]).getD j (fun _ => false))) ⊆
        U.biUnion (fun j => supp flag t (s.getD j (fun _ => false))) := by
      intro i hi
      obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
      by_cases eq : j = s.length
      · subst j
        have hv : i ∈ supp flag t v := by simpa using hij
        obtain ⟨a,ha,hai⟩ := Finset.mem_biUnion.mp (sub hv)
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_union_right _ ha,hai⟩
      · have hd : (s ++ [v]).getD j (fun _ => false) = s.getD j (fun _ => false) := by
          by_cases hj : j < s.length
          · exact List.getD_append _ _ _ _ hj
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hj⟩),hd ▸ hij⟩
    have hc := Finset.card_union_le (W.erase s.length) parents
    rw [Finset.card_erase_of_mem incl] at hc
    have hw := Finset.card_pos.mpr ⟨_,incl⟩
    have hU := h U
    have := Finset.card_le_card hs
    change U.card ≤ _ at hc
    omega
  · have eq : W.biUnion (fun j => supp flag t ((s ++ [v]).getD j (fun _ => false))) =
        W.biUnion (fun j => supp flag t (s.getD j (fun _ => false))) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      have ne : j ≠ s.length := fun e => incl (e ▸ hj)
      by_cases lt : j < s.length
      · rw [List.getD_append _ _ _ _ lt]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    rw [eq]; have := h W; omega


private theorem appendGate {s : List Column} {q : Nat} (h : Count flag t s q) (g : Gate) :
    Count flag t (step s g) (q+charge t s g) := by
  obtain ⟨op,i,j⟩ := g
  cases op
  · by_cases on : newWire s (false,i,j) t = true
    · have z : charge t s (false,i,j) = 0 := by simp [charge,on]
      rw [z]
      apply grow flag t h _ ∅ (by simp)
      simp [supp,on]
    · have z : charge t s (false,i,j) = 1 := by simp [charge,Bool.eq_false_iff.mpr on]
      rw [z]
      apply grow flag t h _ {i,j} (by exact le_trans (Finset.card_insert_le _ _) (by simp))
      simpa [newWire,wire] using cutOr flag t (wire s i) (wire s j)
  · change Count flag t _ (q+0)
    let k := if wire s i t then j else i
    apply grow flag t h _ {k} (by simp)
    simp only [Finset.singleton_biUnion]
    have hh := cutAnd flag t (wire s i) (wire s j)
    change _ ⊆ supp flag t (wire s k)
    cases e : wire s i t <;> simpa only [newWire,k,e,Bool.false_eq_true,ite_false,ite_true] using hh

private theorem run (gs : List Gate) (z : List Column × Nat) (h : Count flag t z.1 z.2) :
    Count flag t (gs.foldl step z.1)
      ((gs.foldl (fun z g => (step z.1 g,z.2 + charge t z.1 g)) z).2) := by
  induction gs generalizing z with
  | nil => exact h
  | cons g gs ih =>
    exact ih (step z.1 g,z.2 + charge t z.1 g) (appendGate flag t h g)

end PEqualNP.Research.PlaneCase35ThirdOrPacking.Core
open PEqualNP.Research.PlaneCase35ThirdOrPacking.Core in
private theorem boundOnPivot : ∀ (m : Nat) (flag : Fin m → Nat) (t : Nat) (s : List Column) (gs : List Gate) (o : Nat),
    (∀ i : Nat, wire s i t = false → (Finset.univ.filter (fun p : Fin m => wire s i (flag p))).card ≤ 1) →
    (∀ p : Fin m, wire (gs.foldl step s) o (flag p) = true) →
    wire (gs.foldl step s) o t = false →
    m ≤ 1 + cost t s gs := by
  intro m flag t s gs o start hp hn
  have init : Count flag t s 0 := by
    intro W
    apply le_trans Finset.card_biUnion_le
    rw [Nat.zero_add,Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i _
    change (supp flag t (wire s i)).card ≤ 1
    cases eq : wire s i t
    · simpa [supp,eq] using start i eq
    · simp [supp,eq]
  have bound := run flag t gs (s,0) init {o}
  have full : supp flag t (wire (gs.foldl step s) o) = Finset.univ := by
    simp [supp,hn,hp]
  simp only [Finset.singleton_biUnion,Finset.card_singleton] at bound
  change (supp flag t (wire _ o)).card ≤ cost t s gs + 1 at bound
  rw [full] at bound
  simpa [Nat.add_comm] using bound

namespace PEqualNP.Research.PlaneCase35ThirdOrPacking.Core
private def words : List Nat := [0xdefc5b7d8dfef58e01d00000000000000000001fbff46c7ec0d278e9cf2d849bd07c060c014074041010000010001,
  0x1bdf8b6f5851fa8bac0d000e800000000000000000000000003f3abb428a1f5400d203c74e2e2d808406da03e001400c0014001510001000100000100012,
  0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688802000001000120,
  0x7f42d65db0b0d83dc550200054302103a1762785e882ea40040900406d5001f62000316208001c2000d8442000002d1408000000000a4040100000000010001204,
  0xe82fb1af0bd105eb32000604b080d00b76d0107ec340000c5c34200083c1c0000ee18c8d00080016c34082001000000000016480a001a001002000000100022040,
  0xdddd8060fd86800000c67e1b838000740fc1f000003dc1e331cc000600002ec1f602838001c40000000000000589c05000221b800050000e800020001000240400,
  0x3fc0fe000007bc0fe31f0e78000030c00000bb83fdc0660f00003e180000000000000000002c4e01b0000707877c000039e00000fb00000000790020002404000,
  0x17707fb8073e0ff000000ff0fc00000000000000000000000058cfc01df000001f07fc3be000003e0ff8000003fc7e00000000000007e070200024080000,
  0x2e1cff003bfc0000003fc1fff873fc00000007f80fffc0000003fc1fff80000000000000000001fff801ff4000240800000,
  0xb8347ec0077f8000000001fd007d6fa01a3f60000000001fe003f6dd0000000001bf0076fe90000000000000000000000000006fdd600000375240002408000008,
  0x6c3fba00000000001ff90007fdbde980000000000037fa00ef7fdaa80000000000000000000000000000000000037efb7e400000007bf336ab900044080000080,
  0x6ffce000f7bfff7357400000000000000000000000000000000000000000000001bfdfb7ff3880000000000fbfe73de6ceef988a0480800000800,
  0x37fe7fedffff383c00000000000003f7ff3c7f9fe7b9efbfe3e1986798808000008000,
  0x890120000000822a055402a282905c448090101248052010a409228085440954408a89016c000091001352d821400926b6429022952aabc8adb000000000000f,
  0x11100440202490048c006053002421640105210124908042a108025500000090600023522db410a00092646b69058810481a93254b7840cc9546f00000000000f0,
  0x20298202492100302980840008ca880000002207000008ca30b3998209800008894c1cb63882c40204800c724612a2735d04018c219311067750000000000f00,
  0x440e0000008e09180b4f0cf00809c0000021119303c2dc1e102e080180120000c7c123092427398f840800c38060184610401c1e67986000000000f000,
  0x2004e0000004210c13001e04c700f00802e02003800260000031fe024301122011c7060f8020400383801f00070230c038000781f8e1fe0781f800000000f0000,
  0x200270040070002700000000707ff001103004444002381c0c03e00040c0003c01e0007f00003811c0c03e0000003c0ffc01e07fe00fe0007fe000000000f00000,
  0x440380088880043801c00e007f80000201c000078003c0000ffc0000070021c00e007f800000001e00ffc00007803ff00001ff80000fffff80000000000f000000,
  0x803c00000f0007c000000fff800000001e000878003c001ff000000000003e000fff80000003c01fff00000007ffc0000001fffffff000000000000000f0000000,
  0x7c00010f000780001fff0000000000000000f80003fffe00000000078003ffff00000000003ffe00000000007fffffffffe000000000000000000000f00000000,
  0x1f00007ffffe00000000000003e0000fffffc00000000000007fffc000000000000003fffffffffffff8000000000000000000000000000000f000000000,
  0xf800001fffff80000000000000000003fffff00000000000000000007ffffffffffffffffffc0000000000000000000000000000000000000000000f0000000000,
  0xffffffe0000000000000000000000003ffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000f00000000000,
  0xfffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000,
  0x1bdf8b6f5851fa8bac0d000e8000000defc5b7d8dfef58e01d3f3abb428a1f5400d203ffff6eefec8d27de9ff2d949bd07d460d514075041110000110013,
  0xff76feddb7ffd83dc55021fd547d6fa3bb7f6785e882ea5fe40bf6dd6d5001f621bf3176fe901c2000d8442000002d140800006fdd6a404037524000241800120c,
  0x202880024900000000008400084a800000000000000008c000b2990000000000890014b61000000000000000000000000000018c200000065240000000000200,
  0x4210413001a00c000e0000000000000000000000000024301102001c5000d002040028280080005003000100000014001500001000000000010000,
  0x3,
  0xc,
  0x3fc0fe000007bc0fe31f0e78000030dfe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f92020003404120,
  0x100000000000,
  0x2009800000210030218084000002080000002007000000c00003818000000000000000000080c00200000070460000031c00000c200000000710000000000100,
  0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000,
  0x10000,
  0x10000000000,
  0x1000000000000,
  0x4603ce0888804638c1f00fe07ff00f0281ee0207b803e6000fff1fe0273031e20f1c7fe0f802041e38ffc1f007f03ffc0381fff81f8ffffff81f8000000f0f0000,
  0xffffffe00f0007c000000fff80000003ffffffffffffffffffffffff80003e000fff80000003c01fff00000007ffc0000001fffffff00000000000f000f0000000,
  0xffffffe88f8047f8c1f00ffffff00f03ffffffffffffffffffffffffa7303fe20fffffe0f803c41fffffc1f007fffffc0381fffffffffffff81f80f000ff0f0000,
  0x200024080000,
  0x200,
  0x37fe7fedffff383c00000000000003f7ff3c7f9fe7b9efbfe3e1986798a08024088000,
  0xde845b418d5e000400100000000000000000001e9e146000800200e80008008000200200000000000000000000000,
  0x6b40503080a40000020000000000000000000000000038321a02801600004003c5402e000080005a00000100000014000000000000000000000000,
  0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688802000001000120,
  0x340064000005800c410200000000101a032078068802a4000010040685000260000002000000c2000000020000000040000000000000000000000000000000000,
  0x2c01a0000001c0320000048000000976101078434000045000000080c040000060800100000000c3000200100000000000000020000000000000000000000000,
  0x1dc00600000000000007003800000040e00d000003c01e13000000200000e019002800000400000000000000009c0000022000000100000000000000000000000,
  0x3fc0fe000007bc0fe31f0e78000030c00000bb83fdc0660f00003e180000000000000000002c4e01b0000707877c000039e00000fb00000000790020002404000,
  0x38003e01f0000000000c00000000000000000000000058c6400d90000001004029e000001a00f8000001843e000000000000008010000000000000,
  0xe00ad0003fc0000000000fe3803640000000000040400000000001f0f80000000000000000000000000f90000000000000,
  0x340ec000000000000000e5000003001a3a400000000015e00346c100000000013600204000000000000000000000000000004a1d200000200200000000000000,
  0x2c00ba00000000000319000000002080000000000003fa000034da2800000000000000000000000000000000000000d87a4000000000000688900000000000000,
  0x2c0ce00006380000104000000000000000000000000000000000000000000000001fd001bf0880000000000005a33900000688880000000000000,
  0x162e1164802100000000000000000077c00c079e00182fb00000080790000000000000,
  0x880120000000802a0150028000000c44009010124805201000092280844409104080010040000091001350d821400906b6001022900000488d90000000000000,
  0x1100440000010008c006043000001040000010024900040a00002410000000000000000000000a00000006068058000001a00000b300000000690000000000020,
  0x2009800000210030218084000002080000002007000000c00003818000000000000000000080c00200000070460000031c00000c200000000710000000000100,
  0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000000004000,
  0x2000e0000004200c03000e000000300802a02003800260000030fe0203010220114002040020400380001f00070000c038000581f800000680f80000000000000,
  0x110300440400038140003400040c0002c0160002100002801c0001a000000000d8400005a20000000688000000000400000,
  0x3000000,
  0x3c0000000003c0000000e7800000001e000878003c0015f000000000001e00017680000003c001ff000000007fc0000000005a3fb00000000000000000000000,
  0x3c00000000078000031f0000000000000000f80003c3fe00000000078001e2f900000000003ede000000000007fc00d87be000000000000000000000000000000,
  0x7bc0fe00000000000001e0000ff87fc000000000000078f64000000000000003ede1ff001bf0f80000000000000000000000000000000000000000,
  0x1fe3ad000000000000000000078f65e2f917680214040000000000000000000000000000000000000000000020000000000,
  0x3fc0fe0000000000000000000000001fe3adff87ffc3ff5f0034fe380000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000,
  0x6b40503080a40000020000000de845b418d5e000400138321a02801600004003ede16e000880205e80008108000214200000000000000000000000,
  0x3740ec000005800c41020e500000301ba3a478068802a55e00346c1685000260136002040000c2000000020000000040000004a1d200000200200000000000000,
  0x2008800000000000000084000002000000000000000000c00002810000000000000000000000000000000000000000000000000c200000000200000000000000,
  0x4200403000a00000020000000000000000000000000020301002001400004002040028000080005000000100000014000000000000000000000000,
  0x0,
  0x0,
  0x3fc0fe000007bc0fe31f0e78000030dfe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f92020003404120,
  0x0,
  0x2009800000210030218084000002080000002007000000c00003818000000000000000000080c00200000070460000031c00000c200000000710000000000100,
  0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000,
  0x0,
  0x0,
  0x0,
  0x2000e0000004200c03000e000000300802a02003800260000030fe0203010220114002040020400380001f00070000c038000581f800000680f80000003000000,
  0x3fc0fe0000003c0000000e780000001fe3adff87ffc3ff5f0034fe380001e00017680000003c001ff000000007fc0000000005a3fb00000000000000000000000,
  0x3fc0fe0000043c0c03000e780000301fe3adff87ffc3ff5f0034fe3a0301e22017680204003c401ff0001f0007fc00c0380005a3fb00000680f80000003000000,
  0x0,
  0x0,
  0x162e1164802100000000000000000077c00c079e00182fb00000080790000000000000]
private def pool : List Column := words.map (fun w r => w.testBit r)
private def packings : List (Nat × List Nat) := [(250, [1, 4, 8, 15, 16, 17, 18, 19, 20, 24, 28, 30, 31, 34, 37, 41, 43, 44, 49]),
  (98, [1, 4, 8, 9, 10, 11, 14, 16, 17, 19, 20, 25, 30, 31, 34, 37, 41, 44, 51]),
  (98, [3, 4, 8, 9, 10, 11, 14, 16, 17, 19, 20, 25, 30, 31, 34, 37, 41, 44, 51]),
  (98, [1, 4, 8, 9, 10, 11, 14, 16, 17, 19, 20, 27, 30, 31, 34, 37, 41, 44, 51]),
  (98, [1, 4, 8, 9, 10, 11, 14, 16, 17, 19, 20, 25, 30, 31, 34, 37, 41, 47, 51]),
  (250, [1, 4, 8, 15, 17, 18, 19, 20, 24, 28, 30, 31, 34, 37, 40, 41, 43, 44, 49])]
private def pivot (b : Fin 6) := (packings.getD b.val (0, [])).1
private def flag (b : Fin 6) (p : Fin 19) := (packings.getD b.val (0, [])).2.getD p.val 0

end PEqualNP.Research.PlaneCase35ThirdOrPacking.Core

open PEqualNP.Research.PlaneCase35ThirdOrPacking.Core in
-- A third OR preserving one packing leaves a debt of eighteen false OR gates.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem boundForColumn : ∀ (b : Fin 6) (z : Column) (gs : List Gate) (o : Nat),
    (z (pivot b) = false → (Finset.univ.filter (fun p : Fin 19 => z (flag b p))).card ≤ 1) →
    (∀ p : Fin 19, wire (gs.foldl step (pool ++ [z])) o (flag b p) = true) →
    wire (gs.foldl step (pool ++ [z])) o (pivot b) = false →
    18 ≤ cost (pivot b) (pool ++ [z]) gs := by
  intro b z gs o hz hp hn
  have small : ∀ b : Fin 6, ∀ i : Fin 90, wire pool i.val (pivot b) = false →
      (Finset.univ.filter (fun p : Fin 19 => wire pool i.val (flag b p))).card ≤ 1 := by decide
  have start (i : Nat) (h : wire (pool ++ [z]) i (pivot b) = false) :
      (Finset.univ.filter (fun p : Fin 19 => wire (pool ++ [z]) i (flag b p))).card ≤ 1 := by
    by_cases inside : i < pool.length
    · have hi : i < 90 := inside
      have eq : wire (pool ++ [z]) i = wire pool i := List.getD_append _ _ _ _ inside
      rw [eq] at h ⊢
      exact small b ⟨i, hi⟩ h
    · by_cases last : i = pool.length
      · subst i
        simpa [wire] using hz (by simpa [wire] using h)
      · have outside : (pool ++ [z]).length ≤ i := by simp; omega
        have eq : wire (pool ++ [z]) i = (fun _ => false) := List.getD_eq_default _ _ outside
        simp [eq]
  have h := boundOnPivot 19 (flag b) (pivot b) (pool ++ [z]) gs o start hp hn
  omega

open PEqualNP.Research.PlaneCase35ThirdOrPacking.Core in
-- Every OR with a guard-masked operand satisfies a packing, for any partner.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem PEqualNP.Research.PlaneCase35ThirdOrPacking : ∀ z : Column,
    ((∃ b : Fin 6, z (pivot b) = false →
          (Finset.univ.filter (fun p : Fin 19 => z (flag b p))).card ≤ 1) ∨
      (∃ (i : Fin 45) (k : Fin 90), z = mix false (wire pool (45 + i.val)) (wire pool k.val))) →
    ∃ b : Fin 6, ∀ (gs : List Gate) (o : Nat),
      (∀ p : Fin 19, wire (gs.foldl step (pool ++ [z])) o (flag b p) = true) →
      wire (gs.foldl step (pool ++ [z])) o (pivot b) = false →
      18 ≤ cost (pivot b) (pool ++ [z]) gs := by
  intro z hz
  suffices hs : ∃ b : Fin 6, z (pivot b) = false →
      (Finset.univ.filter (fun p : Fin 19 => z (flag b p))).card ≤ 1 by
    obtain ⟨b, hb⟩ := hs
    exact ⟨b, fun gs o => boundForColumn b z gs o hb⟩
  rcases hz with hz | ⟨i, k, rfl⟩
  · exact hz
  · have masked : ∀ i : Fin 45, ∃ b : Fin 6,
        wire pool (45 + i.val) (pivot b) = true ∨
        ∀ p : Fin 19, wire pool (45 + i.val) (flag b p) = false := by decide
    obtain ⟨b, hb⟩ := masked i
    refine ⟨b, ?_⟩
    intro off
    have h := Bool.or_eq_false_iff.mp (show
      (wire pool (45 + i.val) (pivot b) || wire pool k.val (pivot b)) = false from off)
    rcases hb with on | empty
    · simp [on] at h
    · have small : ∀ b : Fin 6, ∀ k : Fin 90, wire pool k.val (pivot b) = false →
          (Finset.univ.filter (fun p : Fin 19 => wire pool k.val (flag b p))).card ≤ 1 := by decide
      simpa [mix, empty] using small b k h.2
