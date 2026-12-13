import Mathlib

theorem OG.S5b508c1d3f7027a579f7c6533dca2a03 : ∀ (n d : ℕ) (a b c e : Finset (Fin n)), a.card ≤ d → b.card ≤ d → c.card ≤ d → e.card ≤ d → ((a ∪ b) ∪ (c ∪ e)).card ≤ 4*d := by
  intro n d a b c e ha hb hc he
  have h₁ := Finset.card_union_le a b
  have h₂ := Finset.card_union_le c e
  have h₃ := Finset.card_union_le (a ∪ b) (c ∪ e)
  omega
