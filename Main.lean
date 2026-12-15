import Mathlib

theorem OG.Sc39a9f829516f4e03d768caa3ed43d10 : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (Y W z v L : V) (G J R : M) (F : V → V → Prop), Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → J Y 2 ≠ 0 → R Y 2 = 0 → W 0 ≠ 0 → W 2 = 0 → R ![1,1,1] 2 ≠ 0 → L 0 = 0 → L 2 ≠ 0 → J L 2 = 0 → G L 1 ≠ 0 → G L 0 * R W 0 = 0 → G L 2 * R W 2 = 0 → z 2 = 0 → v 2 ≠ 0 → F z v → (∀ u w, F u w → F (G u) (R w)) → (∀ u w, F u w → J u 2 = 0 ∧ u 0 ≠ 0 ∧ w 0 ≠ 0 ∧ u 2 * w 2 = 0) → (∀ (Y z : V) (J : M), Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → J Y 2 ≠ 0 → z 0 ≠ 0 → z 2 = 0 → J z 2 = 0 → ∀ u : V, u 2 = 0 → J u 2 = 0 → u 0 * z 1 = u 1 * z 0) → (∀ (Y W v : V) (R : M), Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → R Y 2 = 0 → W 0 ≠ 0 → W 2 = 0 → v 2 ≠ 0 → R v 2 = 0 → R v 0 ≠ 0 → R ![1,1,1] 2 ≠ 0 → R W 2 ≠ 0 ∧ R (R v) 2 ≠ 0) → (∀ (Y z L : V) (G J : M), Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → J Y 2 ≠ 0 → z 0 ≠ 0 → z 2 = 0 → L 0 = 0 → L 2 ≠ 0 → J z 2 = 0 → J L 2 = 0 → G z 2 ≠ 0 → J (G z) 2 = 0 → J (G (G z)) 2 = 0 → G L 2 = 0 → G L 1 ≠ 0 → (∀ u : V, u 2 = 0 → J u 2 = 0 → u 0 * z 1 = u 1 * z 0) → G L 0 ≠ 0 ∧ G L 0 * z 1 = G L 1 * z 0) → (G z 2 = 0 ∧ G z 0 * z 1 = G z 1 * z 0) ∨ (G z 2 ≠ 0 ∧ G (G z) 2 = 0 ∧ G (G z) 0 * z 1 = G (G z) 1 * z 0 ∧ G L 0 * z 1 = G L 1 * z 0 ∧ R W 0 = 0 ∧ R W 2 ≠ 0) := by
  intro V M Y W z v L G J R F ya yb yc jy ry wa wc r l0 l2 jl gl h0 h2 zc vc f step inv a b c
  obtain ⟨jz,za,_,_⟩ := inv _ _ f
  have line := a Y z J ya yb yc jy za zc jz
  have f1 := step _ _ f
  obtain ⟨jg,_,ra,p⟩ := inv _ _ f1
  by_cases gz : G z 2 = 0
  · exact Or.inl ⟨gz,line _ gz jg⟩
  have rv := (mul_eq_zero.mp p).resolve_left gz
  obtain ⟨rw,rr⟩ := b Y W v R ya yb yc ry wa wc vc rv ra r
  obtain ⟨jj,_,_,pp⟩ := inv _ _ (step _ _ f1)
  have gg := (mul_eq_zero.mp pp).resolve_right rr
  have g2 := (mul_eq_zero.mp h2).resolve_right rw
  obtain ⟨nz,eq⟩ := c Y z L G J ya yb yc jy za zc l0 l2 jz jl gz jg jj g2 gl line
  exact Or.inr ⟨gz,gg,line _ gg jj,eq,(mul_eq_zero.mp h0).resolve_left nz,rw⟩
