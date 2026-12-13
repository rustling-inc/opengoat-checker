import Mathlib

theorem OG.S10b3905676ee516900f0efbb33c5093e : ∀ n r d : ℕ, ∀ C : Finset (Finset (Fin n)), (∀ S ∈ C, 2^d*S.card^r ≤ 2^S.card*d^r) → 2^d*C.sum (fun S => S.card^r) ≤ C.sum (fun S => 2^S.card)*d^r := by
  intro n r d C h
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum h
