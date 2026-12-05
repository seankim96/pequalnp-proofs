import PEqualNP.Defs.MetaComplexityLgpMono

/-! Canonical conjunction masks for two disjoint transversals of tight positive
packings. The masks depend only on the selected positive rows. -/
namespace PEqualNP.Research.TransversalMaskProof

private def Fits (a x : Nat) := a &&& x = a

private theorem trans {a b c : Nat} (hab : Fits a b) (hbc : Fits b c) : Fits a c := by
  unfold Fits at *
  calc a &&& c = (a &&& b) &&& c := by rw [hab]
       _ = a := by rw [Nat.and_assoc, hbc, hab]

private theorem foldSpec (xs : List Nat) (seed : Nat) :
    (∀ x ∈ xs, Fits (xs.foldr Nat.land seed) x) ∧
    ∀ a, Fits a seed → (∀ x ∈ xs, Fits a x) → Fits a (xs.foldr Nat.land seed) := by
  induction xs with
  | nil => simp [Fits]
  | cons y ys ih =>
    constructor
    · intro x hx
      change Fits (y &&& ys.foldr Nat.land seed) x
      rcases List.mem_cons.mp hx with rfl | h
      · unfold Fits
        simp [Nat.and_comm]
      · apply trans _ (ih.1 x h)
        unfold Fits
        simp
    · intro a ha h
      change a &&& (y &&& ys.foldr Nat.land seed) = a
      rw [← Nat.and_assoc, show a &&& y = a from h y (by simp)]
      exact ih.2 a ha (fun x hx => h x (by simp [hx]))

end PEqualNP.Research.TransversalMaskProof

open PEqualNP.Research.TransversalMaskProof in
theorem PEqualNP.Research.PlaneTightTransversalMasks :
  ∀ (m n : Nat) (rows : Fin (m+1) → Fin n → Nat) (pivot : Fin (m+1) → Nat)
    (i j : Fin (m+1) → Fin n),
  let fits := fun (a x : Nat) => a &&& x = a
  let legal := fun (f : Fin (m+1) → Fin n) (a : Nat) =>
    ∀ r, ¬ fits a (pivot r) ∧ ∀ k, (fits a (rows r k) ↔ k = f r)
  let canonical := fun (f : Fin (m+1) → Fin n) =>
    (List.ofFn (fun r => rows r (f r))).foldr Nat.land (rows 0 (f 0))
  ((∃ a b : Nat, legal i a ∧ legal j b ∧ ∀ r, i r ≠ j r) ↔
    legal i (canonical i) ∧ legal j (canonical j) ∧ ∀ r, i r ≠ j r) := by
  intro m n rows pivot i j fits legal canonical
  have lift (f : Fin (m+1) → Fin n) (a : Nat) (ok : legal f a) : legal f (canonical f) := by
    let xs := List.ofFn (fun r => rows r (f r))
    have member (r) : rows r (f r) ∈ xs := List.mem_ofFn.mpr ⟨r,rfl⟩
    have h := foldSpec xs (rows 0 (f 0))
    have sub : Fits a (canonical f) := h.2 a (((ok 0).2 _).mpr rfl) (by
      intro x hx
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hx
      exact ((ok r).2 _).mpr rfl)
    intro r
    refine ⟨fun hn => (ok r).1 (trans sub hn), fun k => ⟨fun hk =>
      ((ok r).2 k).mp (trans sub hk), ?_⟩⟩
    rintro rfl
    exact h.1 _ (member r)
  constructor
  · rintro ⟨a,b,ha,hb,hne⟩
    exact ⟨lift i a ha, lift j b hb, hne⟩
  · rintro ⟨hi,hj,hne⟩
    exact ⟨canonical i, canonical j, hi, hj, hne⟩
