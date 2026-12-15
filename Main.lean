import Mathlib

theorem OG.Sc9934a18853715525b818cdc5c8ce45b : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (X Y Z : V) (G J N : M), X 0 = 0 → X 1 ≠ 0 → X 2 = 0 → G (G X) 0 = 0 → G (G X) 1 ≠ 0 → G (G X) 2 = 0 → N Y 2 ≠ 0 → N Z 2 ≠ 0 → G X 0 = 0 → G X 2 ≠ 0 → J X 2 * N Y 2 = 0 → J (G (G (G X))) 2 * N Z 2 = 0 → ∀ v : V, v 0 = 0 → J v 2 = 0 := by
  intro V M X Y Z G J N a b c d e f g h j k l m v hv
  have scale (u x : V) (hu : u 0 = 0) (hu' : u 2 = 0) (hx : x 0 = 0) (hx' : x 2 = 0) : x 1 • u = u 1 • x := by
    ext i
    change x 1 * u i = u 1 * x i
    fin_cases i <;> simp [hu,hu',hx,hx',mul_comm] <;> ring
  have x := (mul_eq_zero.mp l).resolve_right g
  have y := (mul_eq_zero.mp m).resolve_right h
  have zero (u : V) (hu : u 0 = 0) (hc : u 2 = 0) (A : M) (hx : A X 2 = 0) : A u 2 = 0 := by
    have eq : A (X 1 • u) 2 = A (u 1 • X) 2 := by rw [scale u X hu hc a c]
    rw [map_smul,map_smul] at eq
    change X 1 * A u 2 = u 1 * A X 2 at eq
    rw [hx,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left b
  have eq : J (G (X 1 • G (G X))) 2 = J (G (G (G X) 1 • X)) 2 := by rw [scale _ _ d f a c]
  simp only [map_smul] at eq
  change X 1 * J (G (G (G X))) 2 = G (G X) 1 * J (G X) 2 at eq
  rw [y,mul_zero] at eq
  have gx := (mul_eq_zero.mp eq.symm).resolve_left e
  let u := G X 2 • v - v 2 • G X
  have ha : u 0 = 0 := by change G X 2 * v 0 - v 2 * G X 0 = 0; rw [j,hv]; ring
  have hc : u 2 = 0 := by change G X 2 * v 2 - v 2 * G X 2 = 0; ring
  have z := zero u ha hc J x
  unfold u at z
  rw [map_sub,map_smul,map_smul] at z
  change G X 2 * J v 2 - v 2 * J (G X) 2 = 0 at z
  rw [gx,mul_zero,sub_zero] at z
  exact (mul_eq_zero.mp z).resolve_left k
