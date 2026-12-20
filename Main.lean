import Mathlib

theorem OG.S653273d7b5b9a171f27f4771d3552fd2 : let d := fun (a b c f : ℕ) ↦ (a-c)+(c-a)+(b-f)+(f-b); ∀ (x y : ℕ → ℕ) (a b c f r w u n : ℕ), d (x u) (y u) a b ≤ r → d (x n) (y n) c f ≤ w → n+r+w = u+d a b c f → (∀ j, u ≤ j → j+1 ≤ n → d (x j) (y j) (x (j+1)) (y (j+1)) = 1) → ∀ i, u ≤ i → i ≤ n → d a b (x i) (y i) = r+(i-u) ∧ d (x i) (y i) c f = w+(n-i) := by
  intro d x y a b c f r w u n l h e step i ui ni
  have tri (a b c f g k : ℕ) : d a b g k ≤ d a b c f + d c f g k := by
    unfold d
    omega
  have path (s t : ℕ) (hs : u ≤ s) (st : s ≤ t) (ht : t ≤ n) : d (x s) (y s) (x t) (y t) ≤ t-s := by
    induction t, st using Nat.le_induction with
    | base => simp [d]
    | succ t st ih =>
      apply le_trans (tri _ _ (x t) (y t) _ _)
      rw [step t (by omega) ht]
      specialize ih (by omega)
      omega
  have rev : d a b (x u) (y u) ≤ r := by unfold d at l ⊢; omega
  have := path u i le_rfl ui ni
  have := path i n ui ni le_rfl
  have := tri a b (x u) (y u) (x i) (y i)
  have := tri (x i) (y i) (x n) (y n) c f
  have := tri a b (x i) (y i) c f
  omega
