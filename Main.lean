import Mathlib

theorem OG.S64f1cf1cbdbf7cbb92befc3a24a1a5bf : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) ↦ (M.getD i.val 0).testBit j.val = false
∀ (p : Equiv.Perm (Fin 25)) (q : Equiv.Perm (Fin 30)), (∀ i j, z (p i) (q j) ↔ z i j) → q 0 = 0 → q 1 = 1 → q 2 = 2 → q 3 = 3 → q 4 = 4 → q 25 = 25 → q 26 = 26 → q 27 = 27 → q 28 = 28 → q 29 = 29 → ∀ i, p i = i := by
  intro M z
  have low : ∀ a : Fin 25, ∀ b : Fin 5, ¬ z a ⟨b.val,by omega⟩ ↔ a.val % 5 = b.val := by
    simp only [z,M,Nat.testBit_eq_decide_div_mod_eq]
    decide +kernel +revert
  have high : ∀ a : Fin 25, ∀ b : Fin 5, ¬ z a ⟨25+b.val,by omega⟩ ↔ a.val / 5 = b.val := by
    simp only [z,M,Nat.testBit_eq_decide_div_mod_eq]
    decide +kernel +revert
  intro p q h h0 h1 h2 h3 h4 h25 h26 h27 h28 h29 i
  have fix (j : Fin 30) (hj : j.val < 5 ∨ 25 ≤ j.val) : q j = j := by
    fin_cases j <;> first | assumption | (exfalso; revert hj; decide)
  have lo : (p i).val % 5 = i.val % 5 := by
    let b : Fin 5 := ⟨i.val%5,by omega⟩
    apply (low (p i) b).mp
    rw [← fix ⟨b.val,by omega⟩ (Or.inl b.isLt),h]
    exact (low i b).mpr rfl
  have hi : (p i).val / 5 = i.val / 5 := by
    let b : Fin 5 := ⟨i.val/5,by omega⟩
    apply (high (p i) b).mp
    rw [← fix ⟨25+b.val,by omega⟩ (Or.inr (Nat.le_add_right 25 b.val)),h]
    exact (high i b).mpr rfl
  exact Fin.ext (by omega)
