import Mathlib

theorem OG.Sabaa0293a982061d8a2c782db5bd41d8 : ∀ (n k : ℕ) (f : Fin n → Fin n) (c : Fin n → Fin k) (s : Fin n → ℕ), (∀ i, f (f i) = i) → (∀ i, c (f i) = c i) → (∀ i, f i ≠ i → s i + s (f i) = 1) → let b := fun a t ↦ ∑ i, if c i = a ∧ s i = t then (1 : ℕ) else 0; (∑ a, (b a 0 - b a 1)) ≤ ∑ i, if f i = i ∧ s i = 0 then (1 : ℕ) else 0 := by
  intro n k f c s inv col flip b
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
  let fix := fun i => if f i = i ∧ s i = 0 then (1:ℕ) else 0
  have bound (a) : b a 0 - b a 1 ≤ ∑ i, if c i = a then fix i else 0 := by
    apply Nat.sub_le_iff_le_add.mpr
    let mov := fun t i => if c i = a ∧ f i ≠ i ∧ s i = t then (1:ℕ) else 0
    have m : ∑ i, mov 0 i = ∑ i, mov 1 i := paired a
    apply le_trans (b := (∑ i, if c i = a then fix i else 0) + ∑ i, mov 0 i)
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      unfold mov fix
      split_ifs <;> grind
    rw [m]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    unfold mov
    split_ifs <;> grind
  apply le_trans (Finset.sum_le_sum (fun a _ => bound a))
  rw [Finset.sum_comm]
  simp [fix]
