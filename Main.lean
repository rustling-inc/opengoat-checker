import Mathlib

theorem OG.S91f488f4363b54b9cd8b87102a612f8c : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (X U Y z : V) (G J R N : M), X 2 = 0 → U 2 = 0 → X 0 * U 1 ≠ X 1 * U 0 → Y 0 = 0 → Y 2 = 0 → R Y 0 ≠ 0 → N Y 0 = 0 → N Y 2 = 0 → N Y 1 ≠ 0 → G (J X) 0 * R (N Y) 0 = 0 → z 2 = 0 → z 0 ≠ 0 → J z 2 = 0 → J z 0 ≠ 0 → J z 0 * z 1 = J z 1 * z 0 → G z 0 ≠ 0 → G (J X) 0 = 0 ∧ G (J U) 0 ≠ 0 := by
  intro V M X U Y z G J R N a b ne d e f g h j p z2 z0 j2 j0 eq nz
  have scale (u x : V) (hu : u 0 = 0) (hu' : u 2 = 0) (hx : x 0 = 0) (hx' : x 2 = 0) : x 1 • u = u 1 • x := by
    ext i
    change x 1 * u i = u 1 * x i
    fin_cases i <;> simp [hu,hu',hx,hx',mul_comm] <;> ring
  have expandV (x u z : V) (a : x 2 = 0) (b : u 2 = 0) (c : z 2 = 0) :
      (x 0 * u 1 - x 1 * u 0) • z = (z 0 * u 1 - z 1 * u 0) • x + (x 0 * z 1 - x 1 * z 0) • u := by
    ext i
    change (x 0 * u 1 - x 1 * u 0) * z i = (z 0 * u 1 - z 1 * u 0) * x i + (x 0 * z 1 - x 1 * z 0) * u i
    fin_cases i <;> simp [a,b,c] <;> ring
  have sc : R (N Y 1 • Y) 0 = R (Y 1 • N Y) 0 := by rw [scale Y (N Y) d e g h]
  rw [map_smul,map_smul] at sc
  change N Y 1 * R Y 0 = Y 1 * R (N Y) 0 at sc
  have rn : R (N Y) 0 ≠ 0 := by
    intro he
    rw [he,mul_zero] at sc
    exact mul_ne_zero j f sc
  have gx := (mul_eq_zero.mp p).resolve_right rn
  refine ⟨gx,?_⟩
  intro gu
  have v := expandV X U z a b z2
  have w := congrArg (fun t : V => G (J t) 0) v
  simp only [map_add,map_smul] at w
  change (X 0 * U 1 - X 1 * U 0) * G (J z) 0 = _ * G (J X) 0 + _ * G (J U) 0 at w
  rw [gx,gu,mul_zero,mul_zero,add_zero] at w
  have gz := (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr ne)
  have t : J z 0 • z = z 0 • J z := by
    ext i
    change J z 0 * z i = z 0 * J z i
    fin_cases i <;> simp [j2,z2,eq] <;> ring
  have l : G (J z 0 • z) 0 = G (z 0 • J z) 0 := by rw [t]
  rw [map_smul,map_smul] at l
  change J z 0 * G z 0 = z 0 * G (J z) 0 at l
  rw [gz,mul_zero] at l
  exact mul_ne_zero j0 nz l
