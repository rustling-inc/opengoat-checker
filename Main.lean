import Mathlib

theorem OG.S6b6c059ceb354149b7f2ace1fc19d446 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z := fun (i : Fin 25) (j : Fin 30) ↦ (M.getD i.val 0).testBit j.val = false
∀ (p : Equiv.Perm (Fin 25)) (q : Equiv.Perm (Fin 30)), (∀ i j, z (p i) (q j) ↔ z i j) → p 1 = 1 → p 5 = 5 → q 0 = 0 → q 25 = 25 → q 1 = 1 ∧ q 26 = 26 := by
  intro M z
  have data : (¬ z 1 1 ∧ (∀ i, ¬ z i 1 → z i 0) ∧ (∀ l, ¬ z 1 l → (∀ i, ¬ z i l → z i 0) → l = 1)) ∧
      (¬ z 5 26 ∧ (∀ i, ¬ z i 26 → z i 25) ∧ (∀ l, ¬ z 5 l → (∀ i, ¬ z i l → z i 25) → l = 26)) := by
    simp only [z,M,Nat.testBit_eq_decide_div_mod_eq]
    decide +kernel +revert
  intro p q h p1 p5 q0 q25
  have fix (x : Fin 25) (j k : Fin 30) (px : p x = x) (qk : q k = k)
      (hx : ¬ z x j) (dis : ∀ i, ¬ z i j → z i k)
      (uniq : ∀ l, ¬ z x l → (∀ i, ¬ z i l → z i k) → l = j) : q j = j := by
    apply uniq
    · rw [← px,h]; exact hx
    · intro i
      obtain ⟨u,rfl⟩ := p.surjective i
      rw [h,← qk,h]
      exact dis u
  exact ⟨fix 1 1 0 p1 q0 data.1.1 data.1.2.1 data.1.2.2,fix 5 26 25 p5 q25 data.2.1 data.2.2.1 data.2.2.2⟩
