import Mathlib

theorem OG.S238ee4ece80f6d493a653a3c749b3a46 : ∀ (m : ℕ), let n := m+1; let d := n*n; let s := (m*d+m)*d; let r := s-1; let w := m*d*d-1; ∀ T : ℕ → ℕ, T 0 = 0 → (∀ i, i+1 ≤ n → T (i+1) = T i + (n*d*d + 2*(n*((d-1)*r)+m*w)) + n*d*d) → T n = 2*(d*d*d + d*(d-1)*r + n*m*w) := by
  intro m n d s r w T init step
  let k := n*d*d + 2*(n*((d-1)*r)+m*w) + n*d*d
  have inv (i : ℕ) (hi : i ≤ n) : T i = i*k := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [step i hi, ih (by omega)]
      unfold k
      ring
  rw [inv n le_rfl]
  unfold k d
  ring
