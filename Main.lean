import Mathlib

theorem OG.S770da20415cdc59369735db63921a126 : ∀ (n m : ℕ) (e : Fin m → Fin n × Bool ≃ Fin (2*n)), let S := fun (i : Fin m) (x : Fin (2*n) → Bool) ↦ ∀ j : Fin n, (x (e i (j,false)) ≠ x (e i (j,true))) ↔ j.val = 0; (¬ ∃ x, ∀ i, S i x) → (∀ i, ∃ x, ∀ h, h ≠ i → S h x) → ∀ r : ℕ, r+3 ≤ m → 2 * (Finset.univ.filter fun x : Fin (2*n) → Bool ↦ ∀ i : Fin m, i.val ≤ r+1 → S i x).card ≤ (Finset.univ.filter fun x : Fin (2*n) → Bool ↦ ∀ i : Fin m, i.val ≤ r → S i x).card := by
  intro n m e S no ex r hr
  let a : Fin m := ⟨r+1,by omega⟩
  let b : Fin m := ⟨r+2,by omega⟩
  obtain ⟨x,hx⟩ := ex a
  obtain ⟨y,hy⟩ := ex b
  let F := fun z : Fin (2*n) → Bool => fun i => xor (xor (x i) (y i)) (z i)
  have inv (z) : F (F z) = z := by
    funext i
    unfold F
    cases x i <;> cases y i <;> cases z i <;> rfl
  have flip (i : Fin m) (z) (h : i.val ≤ r+1) (hz : S i z) : S i (F z) ↔ S i x := by
    have ne : i ≠ b := by intro q; subst i; simp [b] at h
    apply forall_congr'
    intro j
    have p := hy i ne j
    have q := hz j
    have aux (u v l k s t : Bool) (hh : (l ≠ k) ↔ (s ≠ t)) :
        (xor (xor u l) s ≠ xor (xor v k) t) ↔ u ≠ v := by
      revert u v l k s t
      decide
    exact iff_congr (aux _ _ _ _ _ _ (p.trans q.symm)) Iff.rfl
  have fail : ¬ S a x := by
    intro ht
    exact no ⟨x,fun i => by by_cases h : i = a; exact h.symm ▸ ht; exact hx i h⟩
  let A := Finset.univ.filter fun z => ∀ i : Fin m, i.val ≤ r+1 → S i z
  let B := Finset.univ.filter fun z => ∀ i : Fin m, i.val ≤ r → S i z
  have sub : A ⊆ B := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi => (Finset.mem_filter.mp hz).2 i (by omega)⟩
  have sub' : A.image F ⊆ B := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i hi
    have h : i.val ≤ r+1 := by omega
    exact (flip i z h ((Finset.mem_filter.mp hz).2 i h)).mpr (hx i (by intro q; subst i; simp [a] at hi))
  have dis : Disjoint A (A.image F) := by
    apply Finset.disjoint_left.mpr
    intro w hw h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact fail ((flip a z le_rfl ((Finset.mem_filter.mp hz).2 a le_rfl)).mp ((Finset.mem_filter.mp hw).2 a le_rfl))
  have le := Finset.card_le_card (Finset.union_subset sub sub')
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (Function.LeftInverse.injective inv),← two_mul] at le
  exact le
