import Mathlib

theorem OG.S27bea47794da17b46044dfc968fb4efd : ∀ (m n r : ℕ), (Finset.range (r + 1)).sum (fun j => Nat.choose (n - 1) j) < 2 ^ m → ∃ H : Fin m → Fin n → ZMod 2, ∀ c : Fin n → ZMod 2, (∀ i : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j => H i j * c j) = 0) → (∃ j : Fin n, c j ≠ 0) → r + 2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => c j ≠ 0)).card := by
  intro m n r
  induction n with
  | zero =>
    intro _
    exact ⟨0, fun c _ ⟨j, _⟩ => Fin.elim0 j⟩
  | succ n ih =>
    intro h
    simp only [Nat.succ_sub_one] at h
    obtain ⟨H, good⟩ := ih (lt_of_le_of_lt (Finset.sum_le_sum (fun j _ =>
      Nat.choose_le_choose j (Nat.sub_le n 1))) h)
    let U := (Finset.univ : Finset (Fin n))
    let S := (Finset.range (r+1)).biUnion fun j => U.powersetCard j
    let f := fun (s : Finset (Fin n)) (i : Fin m) => ∑ j ∈ s, H i j
    have hs : S.card < 2 ^ m := by
      refine lt_of_le_of_lt Finset.card_biUnion_le ?_
      simpa [U, Finset.card_powersetCard] using h
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (S.image f).card < (Finset.univ : Finset (Fin m → ZMod 2)).card by
        simpa [Fintype.card_fun, ZMod.card] using lt_of_le_of_lt Finset.card_image_le hs)
    refine ⟨fun i => Fin.cons (v i) (H i), ?_⟩
    intro c hc hn
    let d := fun j : Fin n => c j.succ
    let s := U.filter fun j => d j ≠ 0
    have he : (Finset.univ.filter fun j => c j ≠ 0).card =
        (if c 0 ≠ 0 then 1 else 0) + s.card := by
      simp only [s, U, Finset.card_filter, Fin.sum_univ_succ, d]
    rw [he]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
    by_cases hz : c 0 = 0
    · simp [hz]
      apply good d
      · simpa [hz, d] using hc
      · obtain ⟨j, hj⟩ := hn
        cases j using Fin.cases with
        | zero => contradiction
        | succ k => exact ⟨k, hj⟩
    · simp only [hz, ne_eq, not_false_eq_true, ite_true]
      by_contra hb
      apply hv
      refine Finset.mem_image.mpr ⟨s, Finset.mem_biUnion.mpr ⟨s.card,
        Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩, ?_⟩
      funext i
      have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      have eq : f s i = ∑ j, H i j * c j.succ := by
        unfold f s U
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        unfold d
        by_cases hj : c j.succ = 0
        · simp [hj]
        · simp [one _ hj]
      rw [eq]
      have hi := hc i
      rw [one _ hz, mul_one] at hi
      have neg : ∀ a : ZMod 2, -a = a := by decide
      exact (eq_neg_of_add_eq_zero_right hi).trans (neg _)
