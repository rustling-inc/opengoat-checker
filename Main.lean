import Mathlib

theorem OG.S0f439142db7147b3947f77580950dcf5 : ∀ (a b x y p q : Fin 3 → ℚ) (s t : ℚ), b 0 = b 1 → (∀ i, a i * b i ≠ 0) → (∀ i j, (a i + x j) * (b i + y j) = 0 ↔ i = j) → (∀ i j, (a i + p j) * (b i + q j) = 0 ↔ i ≠ j) → (∀ i, (a i + s) * (b i + t) = 0) → ∀ u v w z : ℚ, x 2 = u * w → p 1 - x 0 = v * w → p 0 - x 1 = u * z → s - p 2 = v * z → x 2 = 0 ∧ b 2 + y 2 = 0 := by
  intro a b x y p q s t hb hn hxy hpq hst u v w z hw hv _ hz
  have ha : a 0 ≠ a 1 := by
    intro he
    have h := (hxy 0 0).2 rfl
    rw [hb, he] at h
    exact (by decide : (1 : Fin 3) ≠ 0) ((hxy 1 0).1 h)
  have hx : a 0 + x 0 = 0 := by
    rcases mul_eq_zero.mp ((hxy 0 0).2 rfl) with h|h
    · exact h
    rw [hb] at h
    exact False.elim ((by decide : (1 : Fin 3) ≠ 0) ((hxy 1 0).1 (by rw [h, mul_zero])))
  have hd (i : Fin 3) := mt (hpq i i).mp (not_not.mpr rfl)
  have hp : a 0 + p 1 = 0 := by
    rcases mul_eq_zero.mp ((hpq 0 1).2 (by decide)) with h|h
    · exact h
    rw [hb] at h
    exact False.elim (hd 1 (by rw [h, mul_zero]))
  have ht : b 0 + t = 0 := by
    by_contra h
    have h' : b 1 + t ≠ 0 := hb ▸ h
    exact ha (by linarith [ (mul_eq_zero.mp (hst 0)).resolve_right h, (mul_eq_zero.mp (hst 1)).resolve_right h'])
  have hb2 : b 2 ≠ b 0 := by
    intro he
    have hy : b 0 + q 2 ≠ 0 := by
      intro h
      exact hd 2 (by rw [he,h,mul_zero])
    have hy' : b 1 + q 2 ≠ 0 := hb ▸ hy
    exact ha (by linarith [(mul_eq_zero.mp ((hpq 0 2).2 (by decide))).resolve_right hy,
      (mul_eq_zero.mp ((hpq 1 2).2 (by decide))).resolve_right hy'])
  have hs := (mul_eq_zero.mp (hst 2)).resolve_right (by intro h; exact hb2 (by linarith))
  have hnv : v ≠ 0 := by
    intro h
    rw [h,zero_mul] at hz
    exact hd 2 (by rw [show a 2 + p 2 = 0 by linarith, zero_mul])
  have ww : w = 0 := (mul_eq_zero.mp (show v*w = 0 by linarith)).resolve_left hnv
  rw [ww,mul_zero] at hw
  refine ⟨hw, (mul_eq_zero.mp ((hxy 2 2).2 rfl)).resolve_left ?_⟩
  intro h
  exact hn 2 (by rw [show a 2 = 0 by linarith, zero_mul])
