import Mathlib

theorem OG.S59bc93bff95b8c3c68fd21b623158429 : open Finset in
let masks : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let clear := fun (r : Fin 25) (j : Fin 30) ↦ (masks.getD r.val 0).testBit j.val = false
let cols := fun s : Finset (Fin 25) ↦ univ.filter fun j : Fin 30 ↦ ∀ r ∈ s, clear r j
let box := fun s : Finset (Fin 25) ↦ s.product (cols s)
let fixed : Finset (Fin 25) := {0,1,5,6,13,23}
let cells := univ.filter fun x : Fin 25 × Fin 30 ↦ x.1 ≠ 0 ∧ clear x.1 x.2
∀ a b : Finset (Fin 25), 0 ∈ a → 0 ∈ b → a.card = 4 →
  (∀ j, clear 0 j → j ∈ cols fixed ∪ cols a ∪ cols b) →
  (b.card ≠ 10 ∨ (cols b).card ≠ 5) →
  ∀ d : Finset (Fin 25), 0 ∉ d → d.card = 10 → (cols d).card = 5 →
  let R := cells \ (box fixed ∪ box a ∪ box b ∪ box d)
  450 ≤ (cells \ (box fixed ∪ box a ∪ box b)).card → R.card = 400 → (box d ∩ (box fixed ∪ box a ∪ box b)) = ∅ := by
  intro masks clear cols box fixed cells a b _ _ _ _ _ d _ hd hc R lo hr
  let U := box fixed ∪ box a ∪ box b
  have sub : cells \ U ⊆ R ∪ box d := by
    intro x hx
    by_cases h : x ∈ box d
    · exact Finset.mem_union_right _ h
    obtain ⟨p,q⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨p,fun he => (Finset.mem_union.mp he).elim q h⟩)
  have size : (box d).card = 50 := by rw [show box d = d ×ˢ cols d from rfl,Finset.card_product,hd,hc]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    apply (Finset.card_union_le R (box d)).trans
    rw [size,hr]
    exact lo)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨p,q⟩ := Finset.mem_inter.mp hx
  have mem : x ∈ R ∪ box d := Finset.mem_union_right _ p
  rw [← eq] at mem
  exact (Finset.mem_sdiff.mp mem).2 q
