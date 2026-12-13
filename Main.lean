import Mathlib

theorem OG.Sf56a6a179dc4da7207f440d04cd91c4e : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), let miss := fun G : Finset (Finset (Fin n)) => (Finset.univ.filter fun R : Finset (Fin n) => ∀ Q ∈ G, ¬ Q ⊆ R).card; ∀ G : Finset (Finset (Fin n)), G ⊆ H → miss H ≤ miss G := by
  intro n H miss G h
  apply Finset.card_le_card
  intro R hR
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun Q hQ =>
    (Finset.mem_filter.mp hR).2 Q (h hQ)⟩
