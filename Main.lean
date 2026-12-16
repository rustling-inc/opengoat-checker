import Mathlib

theorem OG.S89efe43597d290ce523c032385408cfb : ∀ (n : ℕ) (j : Fin n), let V := Fin n → ZMod 2; ∀ (K : Type) [Field K] (E : K ≃ V), (∀ a b, E (a + b) = E a + E b) → let L : K → ZMod 2 := fun a ↦ ∑ i, if i = j then 0 else E a i; ∀ i : Fin n, i ≠ j → L (E.symm (fun r ↦ if r = i then 1 else 0)) = 1 := by
  intro n j V K inst E _ L i h
  unfold L
  rw [E.apply_symm_apply, Finset.sum_eq_single i]
  · simp [h]
  · intro b _ ne
    simp [ne]
  · simp
