import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import PEqualNP.Defs.MetaComplexityLgpMono

/-! Two extremal 18-term monotone DNFs for the 46-wire bank after Case 35
OR ranks (14,61,2576), restricted to the 52 positives and pivots 46 and 198.
Every feasible DNF accepts the entire truth set of at least one of these two. -/
private abbrev sub (a b : Nat) := a &&& b = a

private theorem chain {a b c : Nat} (h : sub a b) (k : sub b c) : sub a c := by
  unfold sub at *
  calc a &&& c = (a &&& b) &&& c := by rw [h]
       _ = a := by rw [Nat.and_assoc,k,h]

private theorem combine {m a b : Nat} (h : sub m a) (k : sub m b) : sub m (a &&& b) := by
  unfold sub at *
  rw [← Nat.and_assoc,h,k]

private theorem intersect (m z : Nat) (xs : List Nat) (h : sub m z)
    (all : ∀ x ∈ xs, sub m x) : sub m (xs.foldr Nat.land z) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact combine (all a (by simp)) (ih (fun x hx => all x (by simp [hx])))

private def anchors : List Nat := [1140858882, 67125250, 21474869252, 4295032896, 67371010, 2753074561028, 402685960, 2748779200528, 136315392, 32800, 4303355968, 3298535932928, 24739011756160, 34816, 3307208704002, 11614195679233, 38482908020992, 38688260100]
private def groups : List (List Nat) := [[1140858882, 2281710080], [67125250, 4294983684], [21474869252], [4295032896, 17592186114048], [67371010, 4295229504], [2753074561028, 2753074561088, 2748913811968], [402685960, 3298670149640], [2748779200528], [136315392], [32800, 2748779200544], [4303355968], [3298535932928, 8389632], [24739011756160, 25288768487552], [34816, 8390656], [3307208704002, 20890737709056], [11614195679233, 8933607473153], [38482908020992, 35184510501376, 52776562331648], [38688260100, 17592219602944]]
private def anchor (i : Fin 18) := anchors.getD i.val 0
private def groupAt (i : Fin 18) := groups.getD i.val []
private def core (i : Fin 18) := ([8192, 16384, 21474869252, 65536, 262144, 2748779593728, 134217736, 2748779200528, 136315392, 32, 4303355968, 1024, 24189255811200, 2048, 3298551660544, 8796160131073, 35184372088832, 33554432] : List Nat).getD i.val 0
private def orphan := 2097168
private def adjusted (k i : Fin 18) := if i = k then core i &&& orphan else core i

theorem PEqualNP.Research.PlaneCase35Rank2576MinimalCovers :
  let ps : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 11614195679233, 2748779200528, 2748779200544, 24739011756160, 67371010, 262176, 4295229504, 35184372351232, 2753074561028, 2753074561088, 24739012149376, 2748913811968, 3298670149640, 25288768487552, 38482908020992, 3298535932928, 2097168, 35184374186240, 136315392, 2099200, 35184376283168, 35184510501376, 35184376284160, 52776562331648, 8933607473153, 4303355968, 8389632, 8390656, 3307208704002, 25288784216192, 3298551662592, 20890737709056, 274978570241, 38688260100, 35184405643520, 17592219602944]
  let ns : List Nat := [21462959428162, 21445519479302]
  let L : List Nat := [8192, 16384, 21474869252, 65536, 262144, 2748779593728, 134217736, 16, 136315392, 32, 4303355968, 1024, 24189255811200, 2048, 3298551660544, 8796160131073, 35184372088832, 33554432]
  let R : List Nat := [8192, 16384, 21474869252, 65536, 262144, 2748779593728, 134217736, 2748779200528, 2097152, 32, 4303355968, 1024, 24189255811200, 2048, 3298551660544, 8796160131073, 35184372088832, 33554432]
  let hit := fun (m x : Nat) => m &&& x = m
  let on := fun (ms : List Nat) (x : Nat) => ∃ m ∈ ms, hit m x
  let solves := fun ms => (∀ x ∈ ps, on ms x) ∧ (∀ n ∈ ns, ¬ on ms n)
  L.length = 18 ∧ R.length = 18 ∧ solves L ∧ solves R ∧
    (∀ (terms : Fin 18 → Nat), (∀ x ∈ ps, ∃ i, hit (terms i) x) →
      (∀ n ∈ ns, ∀ i, ¬ hit (terms i) n) →
      (∀ x, on L x → ∃ i, hit (terms i) x) ∨
      (∀ x, on R x → ∃ i, hit (terms i) x)) := by
  intro ps ns L R hit on solves
  have validL : solves L := by decide
  have validR : solves R := by decide
  refine ⟨rfl,rfl,validL,validR,?_⟩
  intro terms hp hn
  have inc : ∀ i, anchor i ∈ ps := by decide
  choose tag good using fun i => hp (anchor i) (inc i)
  have incompat : ∀ i j : Fin 18, i ≠ j → ∀ x ∈ groupAt j,
      ∃ n ∈ ns, sub (anchor i &&& x) n := by
    intro i
    fin_cases i <;> decide
  have starts : ∀ i, anchor i ∈ groupAt i := by decide
  have unique (i j : Fin 18) (x : Nat) (mem : x ∈ groupAt j)
      (yes : sub (terms (tag i)) x) : i = j := by
    by_contra ne
    obtain ⟨n,hnmem,bits⟩ := incompat i j ne x mem
    exact hn n hnmem (tag i) (chain (combine (good i) yes) bits)
  have inj : Function.Injective tag := by
    intro i j eq
    apply unique i j (anchor j) (starts j)
    rw [eq]
    exact good j
  have surj := Finite.surjective_of_injective inj
  have inside : ∀ j, ∀ x ∈ groupAt j, x ∈ ps := by decide
  have folded : ∀ j, (groupAt j).foldr Nat.land (anchor j) = core j := by decide
  have bounds (j : Fin 18) : sub (terms (tag j)) (core j) := by
    rw [← folded]
    apply intersect _ _ _ (good j)
    intro x hx
    obtain ⟨t,ht⟩ := hp x (inside j x hx)
    obtain ⟨i,rfl⟩ := surj t
    obtain rfl := unique i j x hx ht
    exact ht
  obtain ⟨t,ht⟩ := hp orphan (by decide)
  obtain ⟨k,rfl⟩ := surj t
  have capped (i : Fin 18) : sub (terms (tag i)) (adjusted k i) := by
    by_cases e : i = k
    · subst i
      simpa [adjusted] using combine (bounds k) ht
    · simpa [adjusted,e] using bounds i
  have only : ∀ i : Fin 18, i ≠ 7 → i ≠ 8 → ∃ n ∈ ns, sub (core i &&& orphan) n := by decide
  have which : k = 7 ∨ k = 8 := by
    by_contra h
    obtain ⟨n,hm,v⟩ := only k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    exact hn n hm (tag k) (chain (combine (bounds k) ht) v)
  have finish (menu : List Nat) (cover : ∀ m ∈ menu, ∃ i, adjusted k i = m) :
      ∀ x, on menu x → ∃ i, hit (terms i) x := by
    intro x ⟨m,hm,hx⟩
    obtain ⟨i,rfl⟩ := cover m hm
    exact ⟨tag i,chain (capped i) hx⟩
  rcases which with h | h
  · left
    apply finish L
    rw [h]
    decide
  · right
    apply finish R
    rw [h]
    decide
