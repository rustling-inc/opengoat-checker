import Mathlib

theorem OG.Sbc0cdb903698aa00b575635a17565463 : let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (G : M) (X U x : V), U 2 = 0 → U 0 ≠ 0 → G U 2 = 0 → G U 0 ≠ 0 → G U 0 * U 1 = G U 1 * U 0 → x 2 = 0 → G x 2 ≠ 0 → G (G x) 2 = 0 → X 2 = 0 → X 0 * U 1 ≠ X 1 * U 0 → G X 0 = 0 → G x 0 ≠ 0 → G (G X) 2 = 0 → X 0 * G (G X) 1 = X 1 * G (G X) 0 → x 0 * G (G x) 1 = x 1 * G (G x) 0 → ∀ v : V, v 2 = 0 → ∀ i : Fin 3, U 0 * U 0 * G (G v) i = G U 0 * G U 0 * v i := by
  intro V M G X U x u2 u0 g2 g0 ge x2 gx ggx X2 det gX gx0 ggX ex ey v hv i
  unfold M V at *
  let d := fun y : V => y 0 * U 1 - y 1 * U 0
  have dx : d x ≠ 0 := by
    intro he
    have q : x 0 * U 1 = x 1 * U 0 := sub_eq_zero.mp he
    have eq : U 0 • x = x 0 • U := by
      ext k
      change U 0 * x k = x 0 * U k
      fin_cases k <;> simp [x2,u2,q] <;> ring
    have p := congrArg (fun w => G w 2) eq
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at p
    change U 0 * G x 2 = x 0 * G U 2 at p
    rw [g2,mul_zero] at p
    exact mul_ne_zero u0 gx p
  have dxX : X 0 * x 1 - X 1 * x 0 ≠ 0 := by
    intro he
    have rel (k : Fin 3) : X k • x = x k • X := by
      ext j
      change X k * x j = x k * X j
      fin_cases k <;> fin_cases j <;> simp [x2,X2] <;> first | ring1 | linear_combination he | linear_combination -he
    have z (k) : X k = 0 := by
      have e := congrArg (fun w => G w 0) (rel k)
      simp only [map_smul,Pi.smul_apply,smul_eq_mul] at e
      change X k * G x 0 = x k * G X 0 at e
      rw [gX,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_right gx0
    exact det (by rw [z 0,z 1];ring)
  let H : M := (U 0 * U 0) • (G.comp G) - (G U 0 * G U 0) • LinearMap.id
  have form (y : V) (k) : H y k = U 0 * U 0 * G (G y) k - G U 0 * G U 0 * y k := by rfl
  have scale : U 0 • G U = G U 0 • U := by
    ext k
    change U 0 * G U k = G U 0 * U k
    fin_cases k <;> simp [g2,u2,ge] <;> ring
  have hu : H U = 0 := by
    ext k
    have e := congrArg (fun w => G w k) scale
    have f := congrFun scale k
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at e f
    change U 0 * G (G U) k = G U 0 * G U k at e
    change U 0 * G U k = G U 0 * U k at f
    rw [form]
    change _ = (0:ℤ)
    linear_combination U 0 * e + G U 0 * f
  have transfer (y : V) (hy : y 2 = 0) (k) : d X * H y k = d y * H X k := by
    have eq : d X • y = d y • X + (X 0 * y 1 - X 1 * y 0) • U := by
      ext j
      change d X * y j = d y * X j + (X 0 * y 1 - X 1 * y 0) * U j
      fin_cases j <;> simp [d,hy,X2,u2] <;> ring
    have l := congrArg (fun w => H w k) eq
    simp only [map_add,map_smul,hu,smul_zero,add_zero,Pi.smul_apply,smul_eq_mul] at l
    exact l
  have h1 : X 0 * H X 1 = X 1 * H X 0 := by rw [form,form]; linear_combination U 0 * U 0 * ex
  have h2 : x 0 * H X 1 = x 1 * H X 0 := by
    apply mul_left_cancel₀ dx
    have e : x 0 * H x 1 = x 1 * H x 0 := by rw [form,form]; linear_combination U 0 * U 0 * ey
    linear_combination d X * e - x 0 * transfer x x2 1 + x 1 * transfer x x2 0
  have zero : H X i = 0 := by
    fin_cases i
    · change H X 0 = 0; apply mul_left_cancel₀ dxX; linear_combination x 0 * h1 - X 0 * h2
    · change H X 1 = 0; apply mul_left_cancel₀ dxX; linear_combination x 1 * h1 - X 1 * h2
    · change H X 2 = 0
      rw [form,ggX,X2];ring
  have e := transfer v hv i
  rw [zero,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr det))
