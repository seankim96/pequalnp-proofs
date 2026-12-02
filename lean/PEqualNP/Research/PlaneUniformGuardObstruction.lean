import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

namespace PEqualNP.Research

private def covers : (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → Prop := fun pos d t => ∀ i, (pos i → t i → d i) ∧ (¬ pos i → d i → t i)

private def fits : (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → List (Nat → Prop) → Prop := fun pos guard d ts => (∀ t ∈ ts, covers pos d t) ∨
    (∀ t ∈ ts, covers pos (fun i => d i ∧ guard i) t)

private theorem pickFailures {α β : Type} (bad : α → β → Prop) (ds : List α) (ts : List β)
    (h : ∀ d ∈ ds, ∃ t ∈ ts, bad d t) :
    ∃ cs : List β, cs.length ≤ ds.length ∧ (∀ t ∈ cs, t ∈ ts) ∧
      ∀ d ∈ ds, ∃ t ∈ cs, bad d t := by
  induction ds with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons d rest ih =>
    obtain ⟨t, ht, badt⟩ := h d (by simp)
    obtain ⟨cs, hc, sub, hits⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨t :: cs, Nat.succ_le_succ hc, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact ht
      · exact sub _ hmem
    · intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact ⟨t, by simp, badt⟩
      · obtain ⟨s, hs, bads⟩ := hits _ hm
        exact ⟨s, List.mem_cons_of_mem _ hs, bads⟩

private theorem smallCore :
    ∀ (pos guard : Nat → Prop) (ds ts : List (Nat → Prop)),
    (∀ d ∈ ds, ¬ fits pos guard d ts) →
    ∃ core : List (Nat → Prop), core.length ≤ ds.length + 1 ∧
      (∀ t ∈ core, t ∈ ts) ∧ ∀ d ∈ ds, ¬ fits pos guard d core := by
  classical
  intro pos guard ds ts excluded
  let safe := fun (t : Nat → Prop) => ∀ i, pos i → t i → guard i
  by_cases allSafe : ∀ t ∈ ts, safe t
  · have fail : ∀ d ∈ ds, ∃ t ∈ ts, ¬ covers pos (fun i => d i ∧ guard i) t := by
      intro d hd
      by_contra! none
      exact excluded d hd (Or.inr none)
    obtain ⟨cs, hc, sub, bad⟩ := pickFailures _ ds ts fail
    refine ⟨cs, by omega, sub, ?_⟩
    intro d hd fit
    obtain ⟨t, ht, miss⟩ := bad d hd
    apply miss
    rcases fit with raw | masked
    · intro i
      have H := raw t ht i
      exact ⟨fun hp hit => ⟨H.1 hp hit, allSafe t (sub t ht) i hp hit⟩,
        fun hn hit => H.2 hn hit.1⟩
    · exact masked t ht
  · push Not at allSafe
    obtain ⟨t, ht, unsafeRead⟩ := allSafe
    have fail : ∀ d ∈ ds, ∃ s ∈ ts, ¬ covers pos d s := by
      intro d hd
      by_contra! none
      exact excluded d hd (Or.inl none)
    obtain ⟨cs, hc, sub, bad⟩ := pickFailures _ ds ts fail
    refine ⟨t :: cs, Nat.succ_le_succ hc, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · exact ht
      · exact sub _ hm
    · intro d hd fit
      rcases fit with raw | masked
      · obtain ⟨s, hs, miss⟩ := bad d hd
        exact miss (raw s (List.mem_cons_of_mem _ hs))
      · apply unsafeRead
        intro i hp hit
        exact ((masked t (by simp) i).1 hp hit).2

private theorem sharp :
    ∀ k : Nat, 0 < k →
    ∃ (pos guard : Nat → Prop) (d : Fin k → Nat → Prop)
      (t : Option (Fin k) → Nat → Prop),
      let read := fun (j : Fin k) (m : Bool) (i : Nat) => d j i ∧ (m = true → guard i)
      (∀ j m, ¬ ∀ s, covers pos (read j m) (t s)) ∧
      ∀ removed, ∃ j m, ∀ s, s ≠ removed → covers pos (read j m) (t s) := by
  intro k hk
  let d := fun (j : Fin k) (i : Nat) => i = 0 ∨ i = j.val + 1
  let t : Option (Fin k) → Nat → Prop
    | none, _ => True
    | some j, i => i ≠ 0 ∧ i ≠ j.val + 1
  refine ⟨(· = 0), fun _ => False, d, t, ?_⟩
  dsimp only
  constructor
  · intro j m h
    cases m with
    | false =>
      have fail := (h (some j) (j.val + 1)).2 (by omega)
      exact (fail ⟨Or.inr rfl, by simp⟩).2 rfl
    | true =>
      exact ((h none 0).1 rfl trivial).2 rfl
  · intro removed
    cases removed with
    | none =>
      refine ⟨⟨0, hk⟩, true, ?_⟩
      intro s hs i
      cases s with
      | none => exact (hs rfl).elim
      | some v =>
        exact ⟨fun hp hv => (hv.1 hp).elim, fun _ hr => (hr.2 rfl).elim⟩
    | some j =>
      refine ⟨j, false, ?_⟩
      intro s hs i
      constructor
      · exact fun hp _ => ⟨Or.inl hp, by simp⟩
      · intro hn hr
        cases s with
        | none => trivial
        | some v =>
          have eq := hr.1.resolve_left hn
          refine ⟨hn, ?_⟩
          intro dup
          apply hs
          apply congrArg some
          apply Fin.ext
          omega

theorem PlaneUniformGuardObstruction :
    (∀ (pos guard : Nat → Prop) (ds ts : List (Nat → Prop)),
    (∀ d ∈ ds, ¬ fits pos guard d ts) →
    ∃ core : List (Nat → Prop), core.length ≤ ds.length + 1 ∧
      (∀ t ∈ core, t ∈ ts) ∧ ∀ d ∈ ds, ¬ fits pos guard d core) ∧
    (∀ k : Nat, 0 < k →
    ∃ (pos guard : Nat → Prop) (d : Fin k → Nat → Prop)
      (t : Option (Fin k) → Nat → Prop),
      let read := fun (j : Fin k) (m : Bool) (i : Nat) => d j i ∧ (m = true → guard i)
      (∀ j m, ¬ ∀ s, covers pos (read j m) (t s)) ∧
      ∀ removed, ∃ j m, ∀ s, s ≠ removed → covers pos (read j m) (t s)) := ⟨smallCore, sharp⟩

end PEqualNP.Research
