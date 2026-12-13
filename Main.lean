import Mathlib

theorem OG.S7ccc08062a6d409775f252323769db1f : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), let pet := fun Q : Finset (Fin n) => SDiff.sdiff Q (H.inf id); (∀ Q ∈ H, 0 < (pet Q).card) → H.inf id ∉ H := by
  intro n H pet h hmem
  have hp := h (H.inf id) hmem
  change 0 < (H.inf id \ H.inf id).card at hp
  simp at hp
