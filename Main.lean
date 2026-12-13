import Mathlib

theorem OG.S5e875d4b33c5e76e850c1689bd9e8ba4 : ∃ x y z a b c d e f g h : Fin 3, z ≠ x ∧ z ≠ y ∧ a ≠ y ∧ a ≠ z ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ z ∧ d ≠ x ∧ d ≠ z ∧ e ≠ x ∧ e ≠ y ∧ f ≠ x ∧ f ≠ y ∧ g ≠ x ∧ g ≠ z ∧ h ≠ x ∧ h ≠ z ∧ e ≠ f := by
  exact ⟨0, 0, 1, 2, 2, 2, 2, 1, 2, 2, 2, by decide⟩
