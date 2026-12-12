import Mathlib

theorem OG.S8d707b89d2d9cec3837c83270ed30f1e :
    ∀ (a b c d : ℤ) (hne : a ≠ b) (h : a*d = b*c),
      ∃ x y : ℤ, a*x+b*y = 0 ∧ c*x+d*y = 0 ∧ x+y ≠ 0 := by
  intro a b c d hne h
  refine ⟨b, -a, by ring, ?_, ?_⟩
  · nlinarith
  · intro hz
    apply hne
    omega
