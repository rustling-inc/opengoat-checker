import Mathlib

theorem OG.S5281d2d40e38c16c5f4fada5dd95803e : ∀ (m : ℕ → ℕ) (n : ℕ),
  let T := fun i : ℕ => if i = 0 then ({∅} : Finset (Finset ℕ)) else (Finset.range (i-1)).powerset.image (fun s => insert (i-1) s)
  (∀ i ≤ n, 1 ≤ m i ∧ m i ≤ 2^(i-1)) →
  ∃ S : ℕ → Finset (Finset ℕ), ∀ i ≤ n, S i ⊆ T i ∧ (S i).card = m i := by
  intro m n T h
  have aux (i : ℕ) : ∃ s : Finset (Finset ℕ), i ≤ n → s ⊆ T i ∧ s.card = m i := by
    by_cases hi : i ≤ n
    · have eq : (T i).card = 2^(i-1) := by
        by_cases z : i = 0
        · simp [T,z]
        simp only [T,ite_eq_right z]
        rw [Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_range]
        intro a ha b hb eq
        dsimp only at eq
        have aa := Finset.mem_powerset.mp ha
        have bb := Finset.mem_powerset.mp hb
        ext x
        by_cases hx : x = i-1
        · subst x
          exact iff_of_false (fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (aa h))) (fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (bb h)))
        simpa [hx] using (show x ∈ insert (i-1) a ↔ x ∈ insert (i-1) b by rw [eq])
      obtain ⟨s,a,b⟩ := Finset.exists_subset_card_eq (s := T i) ((h i hi).2.trans_eq eq.symm : m i ≤ (T i).card)
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose S hs using aux
  exact ⟨S,hs⟩
