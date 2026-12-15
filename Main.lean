import Mathlib

theorem OG.Sa53ddf36a1803617cc30fec7c6cb974e : (let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (P X U L Q W Y : V) (G A H R K B : M), X 0 * U 1 ≠ X 1 * U 0 → H (G P) 0 ≠ 0 → B (R Q) 0 ≠ 0 → G P 0 * R Q 0 = 0 → W 2 = 0 → W 0 ≠ 0 → Y 0 = 0 → Y 2 = 0 → R Y = W → K Q = Y → K Y 2 ≠ 0 → R ![1,1,1] 2 ≠ 0 → X 2 = 0 → U 2 = 0 → U 0 ≠ 0 → G P 2 * R Q 2 = 0 → G (G P) 2 * R (R Q) 2 = 0 → G (G P) 0 * R (R Q) 0 = 0 → H U 0 * B (K Y) 0 = 0 → U 1 ≠ 0 → G (G U) 1 ≠ 0 → U 0 * K Y 0 = 0 → G U 0 * R (K Y) 0 = 0 → G (G U) 0 * R (R (K Y)) 0 = 0 → G U 2 * R (K Y) 2 = 0 → G (G U) 2 * R (R (K Y)) 2 = 0 → A L 1 ≠ 0 → A L 0 * K W 0 = 0 → A L 2 * K W 2 = 0 → G (A L) 2 * R (K W) 2 = 0 → Y 1 ≠ 0 → R W 2 = 0 → B Q 0 ≠ 0 → H L 0 * B W 0 = 0 → L 0 * W 0 = 0 → G (A L) 0 * R (K W) 0 = 0 → A (A L) 2 * K (K W) 2 = 0 → G (A (A L)) 2 * R (K (K W)) 2 = 0 → H X 0 * B Y 0 = 0 → H (A L) 0 * B (K W) 0 = 0 → A P = X → A X = U → G X = L → L 2 ≠ 0 → H P 0 ≠ 0 → G L 0 * R W 0 = 0 → G (A (G P)) 2 * R (K (R Q)) 2 = 0 → G U 1 ≠ 0 → K (K Y) 1 ≠ 0 → G (A U) 2 * R (K (K Y)) 2 = 0 → G (A (A U)) 2 * R (K (K (K Y))) 2 = 0 → H (G (A U)) 0 * B (R (K (K Y))) 0 = 0 → G (G L) 0 * R (R W) 0 = 0 → False) → let V := Fin 3 → ℤ; let M := V →ₗ[ℤ] V; ∀ (P X U L Q W Y : V) (G A H R K B : M) (D E : V → V → Prop), D (G P) (R Q) → E (A P) (K Q) → (∀ x y, D x y → D (G x) (R y)) → (∀ x y, D x y → E (A x) (K y)) → (∀ x y, E x y → E (G x) (R y)) → (∀ x y, E x y → E (A x) (K y)) → (∀ x y, D x y → x 0 * y 0 = 0 ∧ x 2 * y 2 = 0 ∧ H x 0 ≠ 0 ∧ B y 0 ≠ 0) → (∀ x y, E x y → x 0 * y 0 = 0 ∧ x 2 * y 2 = 0 ∧ x 1 ≠ 0 ∧ y 1 ≠ 0 ∧ H x 0 * B y 0 = 0) → X 0 * U 1 ≠ X 1 * U 0 → W 2 = 0 → W 0 ≠ 0 → Y 0 = 0 → Y 2 = 0 → R Y = W → K Q = Y → K Y 2 ≠ 0 → R ![1,1,1] 2 ≠ 0 → X 2 = 0 → U 2 = 0 → U 0 ≠ 0 → R W 2 = 0 → B Q 0 ≠ 0 → A P = X → A X = U → G X = L → L 2 ≠ 0 → H P 0 ≠ 0 → False := by
  intro h V M P X U L Q W Y G A H R K B D E dp ep dg da eg ea dd ee hdet w2 w0 y0 y2 ry kq ky rr x2 u2 u0 rw2 bq ap ax gx l2 hp
  have ex : E X Y := by rwa [ap,kq] at ep
  have eu : E U (K Y) := by rw [← ax]; exact ea _ _ ex
  have egu := eg _ _ eu
  have eggu := eg _ _ egu
  have el : E L W := by rw [← gx,← ry]; exact eg _ _ ex
  have eal := ea _ _ el
  have egal := eg _ _ eal
  have eaal := ea _ _ eal
  have egaal := eg _ _ eaal
  have eau := ea _ _ eu
  have egau := eg _ _ eau
  have eaau := ea _ _ eau
  have egaau := eg _ _ eaau
  have egl := eg _ _ el
  have eggl := eg _ _ egl
  have egagp := eg _ _ (da _ _ dp)
  obtain ⟨da1,da2,da3,da4⟩ := dd _ _ dp
  obtain ⟨db1,db2,db3,db4⟩ := dd _ _ (dg _ _ dp)
  obtain ⟨u0a,u0b,u0c,u0d,u0e⟩ := ee _ _ ex
  obtain ⟨u1a,u1b,u1c,u1d,u1e⟩ := ee _ _ eu
  obtain ⟨u2a,u2b,u2c,u2d,u2e⟩ := ee _ _ egu
  obtain ⟨u3a,u3b,u3c,u3d,u3e⟩ := ee _ _ eggu
  obtain ⟨u4a,u4b,u4c,u4d,u4e⟩ := ee _ _ el
  obtain ⟨u5a,u5b,u5c,u5d,u5e⟩ := ee _ _ eal
  obtain ⟨u6a,u6b,u6c,u6d,u6e⟩ := ee _ _ egal
  obtain ⟨u7a,u7b,u7c,u7d,u7e⟩ := ee _ _ eaal
  obtain ⟨u8a,u8b,u8c,u8d,u8e⟩ := ee _ _ egaal
  obtain ⟨u9a,u9b,u9c,u9d,u9e⟩ := ee _ _ eau
  obtain ⟨u10a,u10b,u10c,u10d,u10e⟩ := ee _ _ egau
  obtain ⟨u11a,u11b,u11c,u11d,u11e⟩ := ee _ _ eaau
  obtain ⟨u12a,u12b,u12c,u12d,u12e⟩ := ee _ _ egaau
  obtain ⟨u13a,u13b,u13c,u13d,u13e⟩ := ee _ _ egl
  obtain ⟨u14a,u14b,u14c,u14d,u14e⟩ := ee _ _ eggl
  obtain ⟨u15a,u15b,u15c,u15d,u15e⟩ := ee _ _ egagp
  apply h P X U L Q W Y G A H R K B <;> assumption
