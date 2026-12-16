import Mathlib

theorem OG.Sab78e42dbc5234af220d045872af40fd : ∀ d : ℕ, ∀ l r : ℕ → ℕ, r 0 = l 0 + 2^d → (∀ i, i+1 ≤ d → (l (i+1) = l i ∧ r (i+1) = (l i+r i)/2) ∨ (l (i+1) = (l i+r i)/2 ∧ r (i+1) = r i)) → r d = l d + 1 := by
  intro d l r hr step
  have inv (i : ℕ) (hi : i ≤ d) : r i = l i + 2^(d-i) := by
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      have e := ih (by omega)
      rw [show d-i = d-(i+1)+1 by omega,pow_succ] at e
      rcases step i hi with a|a <;> omega
  simpa using inv d le_rfl
