import Mathlib

theorem OG.Sc00e82d3c3a5392b98ae2758feeffc95 : ∀ (d q : ℕ) (x : ℕ → Bool) (z : ℕ → Bool × Bool), 1 ≤ d → (∀ i, z (i+1) = if i % d = 0 then (x i,false) else ((if x i = true then true else (z i).1), (if x i = true ∧ (z i).1 = true then true else (z i).2))) → ∀ r, 1 ≤ r → r ≤ d → ((z (q*d+r)).1 = true ↔ ∃ i, q*d ≤ i ∧ i+1 ≤ q*d+r ∧ x i = true) := by
  intro d q x z hd step r hr bound
  induction r, hr using Nat.le_induction with
  | base =>
    rw [step, Nat.mul_mod_left,if_pos rfl]
    constructor
    · exact fun h => ⟨q*d,le_rfl,le_rfl,h⟩
    · rintro ⟨i,l,r,h⟩
      rwa [show i = q*d by omega] at h
  | succ r hr ih =>
    have ne : (q*d+r)%d ≠ 0 := by
      rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : r < d)]
      omega
    rw [← Nat.add_assoc,step,if_neg ne]
    specialize ih (by omega)
    by_cases h : x (q*d+r) = true
    · simp only [h,ite_true,true_iff]
      exact ⟨q*d+r,by omega,le_rfl,h⟩
    · simp only [if_neg h,ih]
      constructor
      · rintro ⟨i,l,r,hx⟩; exact ⟨i,l,by omega,hx⟩
      · rintro ⟨i,l,u,hx⟩
        have : i ≠ q*d+r := by intro e; exact h (e ▸ hx)
        exact ⟨i,l,by omega,hx⟩
