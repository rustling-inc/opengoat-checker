import Mathlib

theorem OG.S624fdc007fa99d61cdb718ba534b810f :
    ∀ (n : ℕ) (y : ℕ → Bool), ∃ x : ℕ → Bool,
      (∀ i, i < n → x i = y i) ∧ ∀ i, i < n → x i = x (n+i) := by
  intro n y
  refine ⟨fun i => if i < n then y i else y (i - n), ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro i hi
    have hni : ¬ n + i < n := by omega
    simp [hi, hni]
