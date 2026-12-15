import Mathlib

theorem OG.S3a573efe30b458d6daa63b70e4c2552e : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (Y W Z : V) (N : M), Y 0 = 0 → Y 1 ≠ 0 → Y 2 = 0 → W 0 ≠ 0 → W 2 = 0 → Z 2 = 0 → N Y 2 ≠ 0 → N W 2 = 0 → N Z 2 = 0 → ∀ i, Z i * W 0 = W i * Z 0 := by
  intro V M Y W Z N a b c d e f g h j i
  have scale (u x : V) (hu : u 0 = 0) (hu' : u 2 = 0) (hx : x 0 = 0) (hx' : x 2 = 0) : x 1 • u = u 1 • x := by
    ext i
    change x 1 * u i = u 1 * x i
    fin_cases i <;> simp [hu,hu',hx,hx',mul_comm] <;> ring
  let u := W 0 • Z - Z 0 • W
  have ha : u 0 = 0 := by change W 0 * Z 0 - Z 0 * W 0 = 0; ring
  have hc : u 2 = 0 := by change W 0 * Z 2 - Z 0 * W 2 = 0; rw [e,f]; ring
  have hu : N u 2 = 0 := by
    unfold u
    rw [map_sub,map_smul,map_smul]
    change W 0 * N Z 2 - Z 0 * N W 2 = 0
    rw [j,h]; ring
  have eq := congrArg (fun x : V => N x 2) (scale u Y ha hc a c)
  change N (Y 1 • u) 2 = N (u 1 • Y) 2 at eq
  rw [map_smul,map_smul] at eq
  change Y 1 * N u 2 = u 1 * N Y 2 at eq
  rw [hu,mul_zero] at eq
  have hb := (mul_eq_zero.mp eq.symm).resolve_right g
  have zero : u i = 0 := by fin_cases i <;> assumption
  change W 0 * Z i - Z 0 * W i = 0 at zero
  linear_combination zero
