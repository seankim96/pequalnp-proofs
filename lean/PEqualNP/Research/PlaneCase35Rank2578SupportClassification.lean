import PEqualNP.Defs.MetaComplexityLgpMono

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev Mask := BitVec 46

private def Covers (xs : List Mask) (s : Mask) : Prop :=
  ∃ x ∈ xs, x &&& s = x

private theorem subTrans {a b c : Mask} (ab : a &&& b = a) (bc : b &&& c = b) :
    a &&& c = a := by
  calc
    a &&& c = (a &&& b) &&& c := congrArg (· &&& c) ab.symm
    _ = a &&& (b &&& c) := BitVec.and_assoc ..
    _ = a := by rw [bc, ab]

/-- For every old base and every selectable bit of the new blocker,
their union contains a base in the next layer. -/
private def advances (b : Mask) (old new : List Mask) : Bool :=
  old.all fun x => (List.range 46).all fun i =>
    !b.getLsbD i || new.any fun y => y &&& (x ||| BitVec.twoPow 46 i) == y

private theorem advance {s b : Mask} {old new : List Mask}
    (cert : advances b old new = true) (hit : b &&& s ≠ 0)
    (covered : Covers old s) : Covers new s := by
  obtain ⟨x,hx,hxs⟩ := covered
  have ex : ∃ i, i < 46 ∧ b.getLsbD i = true ∧ s.getLsbD i = true := by
    apply Classical.byContradiction
    intro none
    apply hit
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have no := fun (h : b.getLsbD i = true ∧ s.getLsbD i = true) =>
      none ⟨i,hi,h⟩
    rw [BitVec.getElem_and]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_zero]
    cases h : b.getLsbD i <;> cases k : s.getLsbD i <;> simp_all
  obtain ⟨i,hi,hb,hs⟩ := ex
  have choices := List.all_eq_true.mp (List.all_eq_true.mp cert x hx) i (List.mem_range.mpr hi)
  simp only [hb,Bool.not_true,Bool.false_or] at choices
  obtain ⟨y,hy,hyx⟩ := List.any_eq_true.mp choices
  refine ⟨y,hy,subTrans (eq_of_beq hyx) ?_⟩
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.and_comm s x, hxs,
      BitVec.and_twoPow, hs]
  rfl

private theorem impliedDisjoint {b d s : Mask} (bd : b &&& d = b)
    (ds : d &&& s = 0) : b &&& s = 0 := by
  calc
    b &&& s = (b &&& d) &&& s := congrArg (· &&& s) bd.symm
    _ = b &&& (d &&& s) := BitVec.and_assoc ..
    _ = 0 := by simp [ds]

private theorem projection {p n s : Mask} :
    (p &&& ~~~n) &&& s = 0 ↔ (p &&& s) &&& (n &&& s) = p &&& s := by
  constructor <;> intro h <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;>
    have k := BitVec.eq_of_getElem_eq_iff.mp h i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_not] at * <;>
    cases hp : p[i] <;> cases hn : n[i] <;> cases hs : s[i] <;> simp_all

/-! Exact monotone projection criterion at Case 35 OR ranks (14,169,2578).
The row interface records the possible directed differences and a positive/negative
witness pair for each minimal difference. The circuit reconstruction is replayed separately. -/
theorem PEqualNP.Research.PlaneCase35Rank2578SupportClassification :
  let ds : List (BitVec 46) := [2, 4, 8, 16, 32, 64, 512, 1024, 2048, 4096, 16384, 16386, 16388, 16400, 17408, 32768, 32800, 34816, 65536, 65544, 65552, 65600, 69632, 131072, 131088, 131104, 262144, 262146, 262176, 262208, 524288, 524292, 524352, 524800, 1048576, 1048584, 1049600, 2097152, 2097168, 2097664, 2099200, 4194304, 4194336, 4194816, 4195328, 4198400, 8388608, 8388672, 8389632, 8390656, 16777216, 16779264, 16781312, 33554432, 33558528, 67108866, 67125250, 67371010, 134217736, 134218240, 134283272, 134742528, 135266312, 136315392, 138412544, 268468224, 268468232, 402653192, 402685960, 1140850689, 1140850690, 2281701384, 2281701888, 4294967300, 4294967360, 4294983684, 4295032896, 4295229504, 4295491588, 4295491648, 4303355968, 8589934594, 8606711808, 8606711810, 8657043458, 8673820674, 17179901952, 17179901956, 21474836484, 21474869252, 34393292800, 34393292804, 38654705668, 38688260100, 274877906945, 274911461376, 274911461377, 274945015809, 274978570241, 549755944960, 549755944976, 549755944992, 549756338176, 549756338180, 549756338240, 549756338688, 549890556416, 554051305476, 554051305536, 1099512676352, 1099512676360, 1099512677376, 1099528404992, 1099528407040, 1099528409088, 1099646894088, 1108118339584, 1108118339586, 1108185448450, 2748779200512, 2748779200528, 2748779200544, 2748779593728, 2748779593732, 2748779593792, 2748779594240, 2748913811968, 2753074561028, 2753074561088, 3298535931904, 3298535931912, 3298535932928, 3298551660544, 3298551662592, 3298551664640, 3298670149640, 3307141595136, 3307141595138, 3307208704002, 4398046511232, 4398046642304, 4398047035520, 4398047559808, 4398063288448, 4947802456192, 4947802849408, 5497559187584, 5497574916224, 7146825711616, 7146826104832, 7696582443008, 7696598171648, 8864812498945, 8865349500928, 8865349500929, 8865416478721, 8865416609793, 8933531975681, 8933540364288, 8933540364289, 8933599084545, 8933607473153, 9415105314816, 9415172423681, 11614128570368, 11614128570369, 11614195679233, 17592186044672, 17592186306816, 17592187093248, 17592188141824, 17592219599104, 18691698721024, 20890721976576, 26456998543361, 26457535545344, 26457535545345, 26457602523137, 26457602654209, 26525718020097, 26525726408704, 26525726408705, 26525785128961, 26525793517569, 27007291359232, 27007291359233, 27007358468097, 29206314614784, 29206314614785, 29206381723649, 35185445838848, 35185445838849, 35185445838850, 35185512947713, 35185512947714, 35186519580672, 35186519580680, 35186519581184, 35186653798408, 35186653798912, 39582418600064, 39582418731136, 39582419124352, 39582419648640, 39582435377280, 40132174545024, 40132174938240, 40681931276416, 40681947005056, 42331197800448, 42331198193664, 42880954531840, 42880970260480]
  let bs : List (BitVec 46) := [2, 4, 8, 16, 32, 64, 512, 1024, 2048, 4096, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 1140850689, 274877906945, 4398046511232, 8864812498945, 8933531975681, 17592186044672, 35185445838848, 35186519580672]
  let bases : List (BitVec 46) := [67108863, 3288326143, 481170554878, 482177187838, 484324663294, 4398113619839, 4401334837119, 4879217065854, 4880223698814, 4882371174270, 9071105146878, 9072111779838, 9074259255294, 13469151657854, 13470158290814, 13472305766270, 17592253153023, 17595474370303, 18073356599038, 18074363231998, 18076510707454, 21990299663999, 21993520881279, 22471403110014, 22472409742974, 22474557218430, 26663291191038, 26664297823998, 26666445299454, 31061337702014, 31062344334974, 31064491810430, 35184439189503, 35665542635518, 35666549268478, 39582485700479, 40063589146494, 40064595779454, 44255477227518, 44256483860478, 48653523738494, 48654530371454, 52776625233663, 53257728679678, 53258735312638, 57174671744639, 57655775190654, 57656781823614, 61847663271678, 61848669904638, 66245709782654, 66246716415614]
  ∀ (ps ns : List (BitVec 46)),
    (∀ p ∈ ps, ∀ n ∈ ns, p &&& ~~~n ∈ ds) →
    (∀ b ∈ bs, ∃ p ∈ ps, ∃ n ∈ ns, p &&& ~~~n = b) →
    ∀ s : BitVec 46,
      (∃ f : BitVec 46 → Prop, (∀ x y, x &&& y = x → f x → f y) ∧
        (∀ p ∈ ps, f (p &&& s)) ∧ (∀ n ∈ ns, ¬ f (n &&& s))) ↔
      ∃ t ∈ bases, t &&& s = t := by
  intro ds bs bases ps ns possible realized s
  have checked : ds.all (fun d => bs.any (fun b => b &&& d == b)) = true := by rfl
  have checked : ds.all (fun d => bs.any (fun b => b &&& d == b)) = true := by rfl
  have dominates (d) (hd : d ∈ ds) : ∃ b ∈ bs, b &&& d = b := by
    obtain ⟨b,hb,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked d hd)
    exact ⟨b,hb,eq_of_beq h⟩
  have dual : (∀ b ∈ bs, b &&& s ≠ 0) ↔ Covers bases s := by
    constructor
    · intro hits
      have layer0 : Covers [0] s := ⟨0, by simp, by simp⟩
      have layer1 : Covers [2] s :=
        advance (b := 2) (by rfl) (hits _ (by decide)) layer0
      have layer2 : Covers [6] s :=
        advance (b := 4) (by rfl) (hits _ (by decide)) layer1
      have layer3 : Covers [14] s :=
        advance (b := 8) (by rfl) (hits _ (by decide)) layer2
      have layer4 : Covers [30] s :=
        advance (b := 16) (by rfl) (hits _ (by decide)) layer3
      have layer5 : Covers [62] s :=
        advance (b := 32) (by rfl) (hits _ (by decide)) layer4
      have layer6 : Covers [126] s :=
        advance (b := 64) (by rfl) (hits _ (by decide)) layer5
      have layer7 : Covers [638] s :=
        advance (b := 512) (by rfl) (hits _ (by decide)) layer6
      have layer8 : Covers [1662] s :=
        advance (b := 1024) (by rfl) (hits _ (by decide)) layer7
      have layer9 : Covers [3710] s :=
        advance (b := 2048) (by rfl) (hits _ (by decide)) layer8
      have layer10 : Covers [7806] s :=
        advance (b := 4096) (by rfl) (hits _ (by decide)) layer9
      have layer11 : Covers [24190] s :=
        advance (b := 16384) (by rfl) (hits _ (by decide)) layer10
      have layer12 : Covers [56958] s :=
        advance (b := 32768) (by rfl) (hits _ (by decide)) layer11
      have layer13 : Covers [122494] s :=
        advance (b := 65536) (by rfl) (hits _ (by decide)) layer12
      have layer14 : Covers [253566] s :=
        advance (b := 131072) (by rfl) (hits _ (by decide)) layer13
      have layer15 : Covers [515710] s :=
        advance (b := 262144) (by rfl) (hits _ (by decide)) layer14
      have layer16 : Covers [1039998] s :=
        advance (b := 524288) (by rfl) (hits _ (by decide)) layer15
      have layer17 : Covers [2088574] s :=
        advance (b := 1048576) (by rfl) (hits _ (by decide)) layer16
      have layer18 : Covers [4185726] s :=
        advance (b := 2097152) (by rfl) (hits _ (by decide)) layer17
      have layer19 : Covers [8380030] s :=
        advance (b := 4194304) (by rfl) (hits _ (by decide)) layer18
      have layer20 : Covers [16768638] s :=
        advance (b := 8388608) (by rfl) (hits _ (by decide)) layer19
      have layer21 : Covers [33545854] s :=
        advance (b := 16777216) (by rfl) (hits _ (by decide)) layer20
      have layer22 : Covers [67100286] s :=
        advance (b := 33554432) (by rfl) (hits _ (by decide)) layer21
      have layer23 : Covers [67100287, 134209150, 1140842110] s :=
        advance (b := 1140850689) (by rfl) (hits _ (by decide)) layer22
      have layer24 : Covers [67100287, 275012116094, 276018749054] s :=
        advance (b := 274877906945) (by rfl) (hits _ (by decide)) layer23
      have layer25 : Covers [67100415, 275012116222, 276018749182, 4398113611391, 4673058627198, 4674065260158] s :=
        advance (b := 4398046511232) (by rfl) (hits _ (by decide)) layer24
      have layer26 : Covers [67100415, 343731592958, 344738225918, 4398113611391, 4741778103934, 4742784736894, 9071105138430, 9072111771390, 13469151649406, 13470158282366] s :=
        advance (b := 8864812498945) (by rfl) (hits _ (by decide)) layer25
      have layer27 : Covers [67100415, 481170546430, 482177179390, 4398113611391, 4879217057406, 4880223690366, 9071105138430, 9072111771390, 13469151649406, 13470158282366] s :=
        advance (b := 8933531975681) (by rfl) (hits _ (by decide)) layer26
      have layer28 : Covers [67100671, 481170546686, 482177179646, 4398113611647, 4879217057662, 4880223690622, 9071105138686, 9072111771646, 13469151649662, 13470158282622, 17592253144831, 18073356590846, 18074363223806, 21990299655807, 22471403101822, 22472409734782, 26663291182846, 26664297815806, 31061337693822, 31062344326782] s :=
        advance (b := 17592186044672) (by rfl) (hits _ (by decide)) layer27
      have layer29 : Covers [67108863, 1140842495, 481170554878, 482177179646, 4398113619839, 4399187353471, 4879217065854, 4880223690622, 9071105146878, 9072111771646, 13469151657854, 13470158282622, 17592253153023, 17593326886655, 18073356599038, 18074363223806, 21990299663999, 21991373397631, 22471403110014, 22472409734782, 26663291191038, 26664297815806, 31061337702014, 31062344326782, 35184439189503, 35665542635518, 39582485700479, 40063589146494, 44255477227518, 48653523738494, 52776625233663, 53257728679678, 57174671744639, 57655775190654, 61847663271678, 66245709782654] s :=
        advance (b := 35185445838848) (by rfl) (hits _ (by decide)) layer28
      have layer30 : Covers bases s :=
        advance (b := 35186519580672) (by rfl) (hits _ (by decide)) layer29
      exact layer30
    · rintro ⟨t,ht,hts⟩ b hb zero
      have allHit : bases.all (fun x => bs.all (fun e => e &&& x != 0)) = true := by rfl
      have h := List.all_eq_true.mp (List.all_eq_true.mp allHit t ht) b hb
      have z := impliedDisjoint (s := b) hts (BitVec.and_comm s b ▸ zero)
      simp [BitVec.and_comm b t, z] at h
  change _ ↔ Covers bases s
  rw [← dual]
  constructor
  · rintro ⟨f,mono,pos,neg⟩ b hb zero
    obtain ⟨p,hp,n,hn,rfl⟩ := realized b hb
    exact neg n hn (mono _ _ (projection.mp zero) (pos p hp))
  · intro hits
    refine ⟨fun x => ∃ p ∈ ps, (p &&& s) &&& x = p &&& s, ?_, ?_, ?_⟩
    · rintro x y hxy ⟨p,hp,hx⟩
      exact ⟨p,hp,subTrans hx hxy⟩
    · intro p hp
      exact ⟨p,hp,BitVec.and_self⟩
    · rintro n hn ⟨p,hp,h⟩
      obtain ⟨b,hb,hbd⟩ := dominates _ (possible p hp n hn)
      exact hits b hb (impliedDisjoint hbd (projection.mpr h))
