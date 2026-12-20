import Mathlib

theorem OG.S705c0af8897d5d94380b3717876c433b : ∀ (w : List Bool) (s : Option (List Bool)) (P : ℕ → Prop) (out : Bool), (∀ n : ℕ, (∃ t : List Bool, s = some t ∧ t.length = n) ↔ w.length = n * n) → (s = none → out = false) → (∀ t, s = some t → (out = true ↔ P t.length)) → (out = true ↔ ∃ n : ℕ, w.length = n * n ∧ P n) := by
  intro w s P out h none someCase
  constructor
  · intro hn
    cases hs : s with
    | none => exact (Bool.noConfusion (hn.symm.trans (none hs)))
    | some t => exact ⟨t.length,(h _).mp ⟨t,hs,rfl⟩,(someCase t hs).mp hn⟩
  · rintro ⟨n,hw,p⟩
    obtain ⟨t,hs,rfl⟩ := (h n).mpr hw
    exact (someCase t hs).mpr p
