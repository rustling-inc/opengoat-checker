import Mathlib

theorem OG.Sa311480d92a56ae65ddc9c21317a0dbf : ∀ (n B r : ℕ) (E : Fin n → Fin n → Prop) (f : Equiv.Perm (Fin n)) (v0 : Fin n) (S : Finset (Fin n)), (∀ u v : Fin n, E u v → Int.natAbs (((f u).val : ℤ) - ((f v).val : ℤ)) ≤ B) → (∀ u ∈ S, ∃ L ≤ r, ∃ p : ℕ → Fin n, p 0 = v0 ∧ p L = u ∧ ∀ t < L, E (p t) (p (t + 1))) → S.card ≤ 2 * r * B + 1 := by
  intro n B r E f v0 S edge path
  let g := fun u => (f u).val + r * B - (f v0).val
  have bound (u) (hu : u ∈ S) :
      (f u).val ≤ (f v0).val + r*B ∧ (f v0).val ≤ (f u).val + r*B := by
    obtain ⟨L,hl,p,h0,hL,hs⟩ := path u hu
    have walk (t : ℕ) (ht : t ≤ L) :
        (f (p t)).val ≤ (f v0).val + t*B ∧ (f v0).val ≤ (f (p t)).val + t*B := by
      induction t with
      | zero => simp [h0]
      | succ t ih =>
        have a := ih (by omega)
        have b := edge _ _ (hs t ht)
        rw [Nat.succ_mul]
        omega
    have a := walk L le_rfl
    rw [hL] at a
    have := Nat.mul_le_mul_right B hl
    omega
  have sub : S.image g ⊆ Finset.range (2*r*B+1) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have := bound u hu
    apply Finset.mem_range.mpr
    unfold g
    rw [mul_assoc]
    omega
  have inj : Set.InjOn g S := by
    intro i hi j hj he
    have a := bound i hi
    have b := bound j hj
    apply f.injective
    apply Fin.ext
    unfold g at he
    omega
  simpa [Finset.card_image_of_injOn inj] using Finset.card_le_card sub
