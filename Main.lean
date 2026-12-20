import Mathlib

theorem OG.S2daa0bccdc162aa0bcf89cb6671a9f01 : ∀ (n k : ℕ) (f : Fin n → Fin n) (c : Fin n → Fin k) (s : Fin n → ℕ), (∀ i, f (f i) = i) → (∀ i, c (f i) = c i) → (∀ i, f i ≠ i → s i + s (f i) = 1) → ∀ a, (∑ i, if c i = a ∧ f i ≠ i ∧ s i = 0 then (1 : ℕ) else 0) = ∑ i, if c i = a ∧ f i ≠ i ∧ s i = 1 then (1 : ℕ) else 0 := by
  intro n k f c s inv col flip
  let e : Equiv.Perm (Fin n) := ⟨f,f,inv,inv⟩
  have paired (a : Fin k) : (∑ i, if c i = a ∧ f i ≠ i ∧ s i = 0 then (1:ℕ) else 0) =
      ∑ i, if c i = a ∧ f i ≠ i ∧ s i = 1 then (1:ℕ) else 0 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    change _ = if c (f i) = a ∧ f (f i) ≠ f i ∧ s (f i) = 1 then 1 else 0
    rw [col,inv]
    by_cases h : f i = i
    · simp [h]
    · have eq : s i = 0 ↔ s (f i) = 1 := by have := flip i h; omega
      simp [h,Ne.symm h,eq]
  exact paired
