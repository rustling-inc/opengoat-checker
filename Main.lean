import Mathlib

theorem OG.S07649088de118d6fa47253767112d16f : ∀ d e t : ℕ → ℕ, (Finset.range 7).sum d ≤ 25 → (Finset.range 7).sum e ≤ 28 → (Finset.range 7).sum t ≤ 18 → (∀ i, i < 7 → 10 ≤ t i + d i + e i) → ∀ i j, i < 7 → j < 7 → 10 < t i + d i + e i → 10 < t j + d j + e j → i = j := by
  intro d e t hd he ht h i j hi hj ai aj
  by_contra ne
  let f := fun k : ℕ => t k + d k + e k
  have bound : ∑ k ∈ Finset.range 7, (10 + (if k = i then 1 else 0) + (if k = j then 1 else 0) : ℕ) ≤ ∑ k ∈ Finset.range 7, f k := by
    apply Finset.sum_le_sum
    intro k hk
    have := h k (Finset.mem_range.mp hk)
    dsimp [f]
    split_ifs with a b b
    · exact (ne (a.symm.trans b)).elim
    · subst k; omega
    · subst k; omega
    · omega
  simp [f,Finset.sum_add_distrib,hi,hj] at bound
  exact (by omega : ¬ (72 : ℕ) ≤ (Finset.range 7).sum t + (Finset.range 7).sum d + (Finset.range 7).sum e) bound
