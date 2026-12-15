import Mathlib

theorem OG.S0a8c782cb040e94c7b7b4b7ce37eeb05 : ∀ a b c d e f : ℕ, a < b → b < c → d < e → e < f → c < f → (∀ x y : ℕ, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (x = d ∨ x = e) → (y = d ∨ y = e) → x = y) → 4 ≤ f := by
  intro a b c d e f ab bc de ef cf h
  by_contra! hf
  have hd : d = a ∨ d = b ∨ d = c := by omega
  have he : e = a ∨ e = b ∨ e = c := by omega
  exact de.ne (h d e hd he (.inl rfl) (.inr rfl))
