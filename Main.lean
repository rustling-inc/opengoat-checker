import Mathlib

theorem OG.S1f5534b90ac77a233ab10c7772f846bb : ∀ (n b : ℕ) (A B C : Fin n → Finset (Fin b)), (∀ k, ∃ v, v ∈ A k) → (∀ x : Fin n → Fin b, (∀ k, x k ∈ A k) → (∀ k, x k ∈ B k) ∨ (∀ k, x k ∈ C k)) → ∀ (i j : Fin n) (u v : Fin b), u ∈ A i → u ∉ B i → v ∈ A j → v ∉ C j → i = j := by
  intro n b A B C hA cover i j u v hu hub hv hvc
  by_contra hij
  choose f hf using hA
  let x := fun k => if k = i then u else if k = j then v else f k
  have hx : ∀ k, x k ∈ A k := by
    intro k
    by_cases hi : k = i
    · subst k
      simpa [x] using hu
    by_cases hj : k = j
    · subst k
      simpa [x, hi] using hv
    simpa [x, hi, hj] using hf k
  rcases cover x hx with h|h
  · exact hub (by simpa [x] using h i)
  · exact hvc (by simpa [x, Ne.symm hij] using h j)
