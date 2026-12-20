import Mathlib

theorem OG.Saa0226f906d3e38a3a1043c312284bf6 : ∀ (n : ℕ) (s p : Fin n → Fin n), (∀ i j, s i = j ↔ p j = i) → ∀ (a : Fin n → ℕ), let D := fun j : Fin n ↦ ((Finset.univ.filter (fun i : Fin n ↦ i = j ∨ s i = j)).image a).card; (∑ j : Fin n, D j) + (∑ j : Fin n, (if a j = a (p j) then 1 else 0 : ℕ)) = 2 * n := by
  intro n s p h a D
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _j : Fin n, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      have eq : Finset.univ.filter (fun i => i = j ∨ s i = j) = ({j,p j} : Finset (Fin n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,h i j]
        exact or_congr Iff.rfl eq_comm
      unfold D
      rw [eq,Finset.image_insert,Finset.image_singleton]
      by_cases e : a j = a (p j)
      · simp [e]
      · simp [e]
    _ = _ := by simp [mul_comm]
