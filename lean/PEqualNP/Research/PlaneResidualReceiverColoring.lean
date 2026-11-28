import Init

namespace PEqualNP.Research.PlaneResidualReceiverColoring

abbrev Column (R : Type) := R → Bool
abbrev Ports (R : Type) (n : Nat) := Fin n → Bool → Column R

/-- Signals obtained from input columns, OR, an allowed guard mask, or a
listed binary AND receiver. Reusing a signal does not change its column. -/
inductive Wire {R : Type} (source guard : Column R → Prop)
    (receiver : Column R → Column R → Prop) : Column R → Prop where
  | input {x} : source x → Wire source guard receiver x
  | join {x y} : Wire source guard receiver x → Wire source guard receiver y →
      Wire source guard receiver (fun r => x r || y r)
  | mask {x g} : Wire source guard receiver x → guard g →
      Wire source guard receiver (fun r => x r && g r)
  | meet {x y} : Wire source guard receiver x → Wire source guard receiver y → receiver x y →
      Wire source guard receiver (fun r => x r && y r)

def listed {R n} (ports : Ports R n) (x y : Column R) :=
  ∃ i, ports i false = x ∧ ports i true = y

def sees {R n} (ports : Ports R n) (side : Fin n → Bool) (a b : R) :=
  ∃ i, ports i (side i) a ≠ ports i (side i) b

def separates {R k m} (edge : R → R → Prop) (fixed : Ports R k) (free : Ports R m) :=
  ∀ s t a b, edge a b → sees fixed s a b ∨ sees free t a b

def residual {R k} (edge : R → R → Prop) (fixed : Ports R k) (a b : R) :=
  edge a b ∧ ∀ i, fixed i false a = fixed i false b ∨ fixed i true a = fixed i true b

private theorem transfer {R : Type} {source guard receiver} {p a b : R}
    (base : ∀ x, source x → x p = true → x a = true ∨ x b = true)
    (masks : ∀ g, guard g → g p = true → g a = true ∧ g b = true)
    (agree : ∀ x y, receiver x y → x a = x b ∨ y a = y b)
    {out} (h : Wire source guard receiver out) :
    out p = true → out a = true ∨ out b = true := by
  induction h with
  | input hx => exact base _ hx
  | join hx hy ix iy =>
    simp only [Bool.or_eq_true]
    intro h
    rcases h with h | h
    · rcases ix h with h | h <;> simp [h]
    · rcases iy h with h | h <;> simp [h]
  | mask hx hg ix =>
    simp only [Bool.and_eq_true]
    rintro ⟨h, g⟩
    obtain ⟨ga, gb⟩ := masks _ hg g
    rcases ix h with ha | hb
    · exact Or.inl ⟨ha, ga⟩
    · exact Or.inr ⟨hb, gb⟩
  | meet hx hy pair ix iy =>
    simp only [Bool.and_eq_true]
    rintro ⟨h, g⟩
    have left := ix h
    have right := iy g
    rcases agree _ _ pair with same | same
    · rw [same] at left
      rcases left with yes | yes <;> rw [same] <;> simp [yes, right]
    · rw [same] at right
      rcases right with yes | yes <;> rw [same] <;> simp [yes, left]

private theorem operand {R n} {ports : Ports R n} {side a b x y}
    (no : ¬ sees ports side a b) (mem : listed ports x y) :
    x a = x b ∨ y a = y b := by
  obtain ⟨i, rfl, rfl⟩ := mem
  have same : ports i (side i) a = ports i (side i) b := by
    apply Classical.byContradiction
    intro h
    exact no ⟨i,h⟩
  cases e : side i
  · exact Or.inl (by simpa [e] using same)
  · exact Or.inr (by simpa [e] using same)

end PEqualNP.Research.PlaneResidualReceiverColoring

open PEqualNP.Research.PlaneResidualReceiverColoring in
/-- A separating circuit distinguishes each edge under every operand selector.
Completing fixed receivers by unrestricted Boolean columns is equivalent to
coloring their residual graph with m-bit words. -/
theorem PEqualNP.Research.PlaneResidualReceiverColoring :
∀ {R : Type} {k m : Nat} (edge : R → R → Prop)
    (fixed : Fin k → Bool → R → Bool),
    let listed := fun {n : Nat} (ports : Fin n → Bool → R → Bool) (x y : R → Bool) =>
      ∃ i, ports i false = x ∧ ports i true = y
    let sees := fun {n : Nat} (ports : Fin n → Bool → R → Bool) (s : Fin n → Bool) (a b : R) =>
      ∃ i, ports i (s i) a ≠ ports i (s i) b
    let separates := fun (free : Fin m → Bool → R → Bool) =>
      ∀ s t a b, edge a b → sees fixed s a b ∨ sees free t a b
    let residual := fun a b => edge a b ∧
      ∀ i, fixed i false a = fixed i false b ∨ fixed i true a = fixed i true b
    let generated := fun (source guard : (R → Bool) → Prop)
        (rec : (R → Bool) → (R → Bool) → Prop) (out : R → Bool) =>
      ∀ (P : (R → Bool) → Prop),
        (∀ x, source x → P x) →
        (∀ x y, P x → P y → P (fun r => x r || y r)) →
        (∀ x g, P x → guard g → P (fun r => x r && g r)) →
        (∀ x y, P x → P y → rec x y → P (fun r => x r && y r)) → P out
    (∀ (free : Fin m → Bool → R → Bool) (source guard : (R → Bool) → Prop) (out : R → Bool),
      generated source guard (fun x y => listed fixed x y ∨ listed free x y) out →
      (∀ a b, edge a b → ∃ p, out p = true ∧ out a = false ∧ out b = false ∧
        (∀ x, source x → x p = true → x a = true ∨ x b = true) ∧
        (∀ g, guard g → g p = true → g a = true ∧ g b = true)) →
      separates free) ∧
    ((∃ free, separates free) ↔
      ∃ color : R → Fin m → Bool, ∀ a b, residual a b → color a ≠ color b) := by
  classical
  intro R k m edge fixed named observed separation unresolvedEdge generated
  constructor
  · intro free source guard out generation tests s t a b e
    have built : Wire source guard (fun x y => listed fixed x y ∨ listed free x y) out :=
      generation _ (fun _ => Wire.input) (fun _ _ => Wire.join)
        (fun _ _ => Wire.mask) (fun _ _ => Wire.meet)
    by_cases hs : sees fixed s a b
    · exact Or.inl hs
    by_cases ht : sees free t a b
    · exact Or.inr ht
    obtain ⟨p,hp,ha,hb,base,masks⟩ := tests a b e
    have carry := transfer base masks (fun x y h => h.elim (operand hs) (operand ht)) built hp
    simp [ha,hb] at carry
  · constructor
    · rintro ⟨free, h⟩
      refine ⟨fun r i => free i false r, ?_⟩
      rintro a b ⟨e, unresolved⟩ eq
      let s := fun (i : Fin k) => decide (fixed i false a ≠ fixed i false b)
      rcases h s (fun _ => false) a b e with ⟨i, diff⟩ | ⟨i, diff⟩
      · by_cases same : fixed i false a = fixed i false b
        · exact diff (by simp [s,same])
        · exact diff (by simpa [s,same] using (unresolved i).resolve_left same)
      · exact diff (congrFun eq i)
    · rintro ⟨color, proper⟩
      refine ⟨fun i _ r => color r i, ?_⟩
      intro s t a b e
      by_cases hs : sees fixed s a b
      · exact Or.inl hs
      right
      have neq := proper a b ⟨e,fun i => operand hs ⟨i,rfl,rfl⟩⟩
      apply Classical.byContradiction
      intro no
      apply neq
      funext i
      apply Classical.byContradiction
      intro diff
      exact no ⟨i,diff⟩
