import Mathlib

theorem OG.Sfe363786537da11329cb481966e4e198 : ∀ (d q : ℕ) (z : ℕ → Bool × Bool) (ok : ℕ → Bool), 1 ≤ d → ok 0 = true → (∀ i, ok (i+1) = if (i+1)%d = 0 then (if (z (i+1)).1 = true ∧ (z (i+1)).2 = false then ok i else false) else ok i) → d = 1 → (z 1).1 = false → (z 2) = (true,false) → ok 2 = false := by
  intro d q z ok hd init step one first second
  subst d
  rw [step 1,step 0]
  simp [first,second]
