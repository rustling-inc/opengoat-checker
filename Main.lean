import Mathlib

theorem OG.S47b0e018e0bbe956b892dcd84211fa10 : let S : Finset (ℕ × ℕ × ℕ) := {(5,4,3),(5,4,0),(5,2,3),(2,4,0),(2,2,6),(1,4,3),(1,1,6),(4,1,0),(4,2,2),(1,3,2),(3,2,3),(3,3,5),(5,6,0),(3,6,1),(4,0,5),(6,0,1),(6,1,4),(1,5,3),(0,5,4)}
S.card = 19 ∧ ∀ i j : ℕ, i < 7 → j < 7 → (S.filter fun z => z.1 = i ∧ z.2.1 = j).card ≤ 2 ∧ (S.filter fun z => z.1 = i ∧ z.2.2 = j).card ≤ 2 ∧ (S.filter fun z => z.2.1 = i ∧ z.2.2 = j).card ≤ 2 := by
  intro S
  constructor
  · decide +revert
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> decide +revert
