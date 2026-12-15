import Mathlib

theorem OG.S8a0ce2d0c19eac1269fa4c5d29273ea5 : ∀ n m s : ℕ, 0 < n → 0 < m → ¬ n ∣ m →
  let q := m / n
  (2*q+1)*(m*n) ≤ m*m + q*(q+1)*s → n*n < s := by
  intro n m s hn _ h q hle
  have a : q*n < m := lt_of_le_of_ne (Nat.div_mul_le_self m n) (fun eq => h ⟨q,eq.symm.trans (Nat.mul_comm q n)⟩)
  have b : m < (q+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self q)
  by_contra! hbad
  have pos : (0:ℤ) < (m - (q:ℤ)*n)*(((q:ℤ)+1)*n-m) := mul_pos (sub_pos.mpr (by exact_mod_cast a)) (sub_pos.mpr (by exact_mod_cast b))
  have bad := hle.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (q*(q+1)) hbad) _)
  zify at bad
  nlinarith only [bad,pos]
