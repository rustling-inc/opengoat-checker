import Mathlib
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
private def ms : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
private def v (i : Fin 25) (j : Fin 30) : ℕ := if (ms.getD i.val 0).testBit j.val then 1 else 0
private def D (d : Fin 6) := univ.filter fun j : Fin 30 => j.val / 5 = d.val
private theorem vpair : ∀ i k : Fin 25, ∑ j, v i j * v k j = if i = k then 6 else 1 := by
  decide +kernel
private theorem vd : ∀ (i : Fin 25) (d : Fin 6), ∑ j ∈ D d, v i j = 1 := by
  decide +kernel
private theorem ds : ∀ d, (D d).card = 5 := by decide +kernel

private def c (U : Finset (Fin 25)) (j : Fin 30) := ∑ i ∈ U, v i j
private def E (U : Finset (Fin 25)) := univ.filter fun j => c U j = 0

private theorem point (U : Finset (Fin 25)) (i : Fin 25) (hi : i ∈ U) :
    ∑ j, v i j * c U j = U.card + 5 := by
  simp only [c, mul_sum]
  rw [sum_comm]
  simp_rw [vpair, show (fun k => if i = k then 6 else 1 : Fin 25 → ℕ) =
    (fun k => (if i = k then 5 else 0) + 1) by funext k; split <;> decide]
  simp [sum_add_distrib, hi, add_comm]

private theorem squares (U : Finset (Fin 25)) :
    ∑ j, c U j ^ 2 = U.card * (U.card + 5) := by
  simp_rw [sq, show ∀ j, c U j * c U j = ∑ i ∈ U, v i j * c U j from
    fun j => (sum_mul U (fun i => v i j) (c U j))]
  rw [sum_comm, sum_congr rfl (fun i hi => point U i hi)]
  simp

private theorem dir (U : Finset (Fin 25)) (d : Fin 6) :
    ∑ j ∈ D d, c U j = U.card := by
  unfold c
  rw [sum_comm]
  simp [vd]

private theorem fibers (f : Fin 30 → ℕ) :
    ∑ d, ∑ j ∈ D d, f j = ∑ j, f j := by
  let g : Fin 30 → Fin 6 := fun j => ⟨j.val / 5, by omega⟩
  have hd : ∀ d, D d = univ.filter (fun j => g j = d) := by
    intro d
    ext j
    simp [D, Fin.ext_iff, g]
  simp_rw [hd]
  exact sum_fiberwise _ g _

private theorem total (U : Finset (Fin 25)) : ∑ j, c U j = 6 * U.card := by
  rw [← fibers]
  simp [dir]

private theorem lower (U : Finset (Fin 25)) (S : Finset (Fin 30)) (q : ℕ) :
    (2*q+1) * (∑ j ∈ S, c U j) + q*(q+1) * (∑ j ∈ S, if c U j = 0 then 1 else 0) ≤
    (∑ j ∈ S, c U j ^ 2) + q*(q+1) * S.card := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_comm (q*(q+1)) S.card,
      show S.card * (q*(q+1)) = ∑ _j ∈ S, q*(q+1) by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split
  · next h => simp [h]
  · rcases le_or_gt (c U j) q with h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]
      nlinarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ c U j from h)
      rw [hk]
      nlinarith

private theorem seven (U : Finset (Fin 25)) (hu : U.card = 7) : (E U).card ≤ 7 := by
  have hh (d : Fin 6) : 4 * (∑ j ∈ D d, if c U j = 0 then 1 else 0) + 9 ≤
      ∑ j ∈ D d, c U j ^ 2 := by
    have a := lower U (D d) 1
    have b := lower U (D d) 2
    rw [dir, hu, ds] at a b
    omega
  have h := sum_le_sum (s := univ) (fun d _ => hh d)
  rw [sum_add_distrib, ← mul_sum, fibers, fibers, squares, hu] at h
  simp [E] at h ⊢
  omega

private theorem eight (U : Finset (Fin 25)) (hu : U.card = 8) : (E U).card ≤ 6 := by
  by_contra! h
  have two (i : Fin 25) (hi : i ∈ U) (j : Fin 30) (hv : v i j ≠ 0) : 2 ≤ c U j := by
    have hs : E U ⊆ E (U.erase i) := by
      intro k hk
      have hz : c U k = 0 := (mem_filter.mp hk).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      unfold c at hz ⊢
      have hh := sum_erase_add _ (fun x => v x k) hi
      omega
    have h7 := seven (U.erase i) (by rw [card_erase_of_mem hi, hu])
    have he := eq_of_subset_of_card_le hs (by omega)
    have ha : c (U.erase i) j + v i j = c U j := sum_erase_add _ (fun x => v x j) hi
    by_contra! hx
    have hj : j ∈ E (U.erase i) := by simp [E, show c (U.erase i) j = 0 by omega]
    rw [← he] at hj
    have := (mem_filter.mp hj).2
    omega
  have bound (j : Fin 30) : c U j = 0 ∨ c U j = 2 ∨ c U j = 3 := by
    by_cases hz : c U j = 0
    · exact Or.inl hz
    obtain ⟨i,hi,hv⟩ : ∃ i ∈ U, v i j ≠ 0 := by
      by_contra! hn
      exact hz (sum_eq_zero hn)
    have ht := two i hi j hv
    have hp := point U i hi
    rw [hu] at hp
    have hh : ∑ k, v i k = 6 := by
      have a := vpair i i
      rw [ite_eq_left rfl] at a
      rw [← a]
      apply sum_congr rfl
      intro k _
      unfold v
      split <;> decide
    have hl : ∑ k, (2 * v i k + if k = j then c U j - 2 else 0) ≤ ∑ k, v i k * c U k := by
      apply sum_le_sum
      intro k _
      split
      · next he =>
          subst k
          have ho : v i j = 1 := by
            unfold v at hv ⊢
            split
            · rfl
            · next h0 => exact (hv (ite_eq_right h0)).elim
          rw [ho, one_mul]
          omega
      · by_cases hk : v i k = 0
        · simp [hk]
        · simpa [mul_comm] using Nat.mul_le_mul_left (v i k) (two i hi k hk)
    rw [sum_add_distrib, ← mul_sum, hh, hp] at hl
    simp at hl
    omega
  have eq (j : Fin 30) : c U j ^ 2 + 6 = 5 * c U j + 6 * (if c U j = 0 then 1 else 0) := by
    rcases bound j with hj|hj|hj <;> rw [hj] <;> decide
  have hs := sum_congr (rfl : (univ : Finset (Fin 30)) = univ) (fun j _ => eq j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, total, squares, hu] at hs
  simp at hs
  omega

private theorem area (U : Finset (Fin 25)) : U.card * (E U).card ≤ 54 := by
  have hh (q : ℕ) : (2*q+1)*(6*U.card) + q*(q+1)*(E U).card ≤ U.card*(U.card+5)+q*(q+1)*30 := by
    have a := lower U univ q
    rw [total, squares] at a
    simpa [E] using a
  have h7 := seven U
  have h8 := eight U
  have a := hh 1
  have b := hh 2
  have d := hh 3
  have e := hh 4
  have hu : U.card ≤ 25 := by simpa using card_le_univ U
  have he : (E U).card ≤ 30 := by simpa using card_le_univ (E U)
  clear hh
  interval_cases U.card <;> omega

theorem OG.Sae6d22d9b874e7dcb5779bca4982ef2f : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
∀ U : Finset (Fin 25),
  U.card * (Finset.univ.filter fun j : Fin 30 => ∀ i ∈ U, (M.getD i.val 0).testBit j.val = false).card ≤ 54 := by
  intro M U
  have he : (univ.filter fun j : Fin 30 => ∀ i ∈ U, (M.getD i.val 0).testBit j.val = false) = E U := by
    ext j
    simp [E, c, v, M, ms]
  rw [he]
  exact area U
