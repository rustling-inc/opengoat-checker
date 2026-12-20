import Mathlib

theorem OG.S50896f479b5bc530ff99e7aab503c9df : ∀ (n m L : ℕ) (A : Fin n → Fin L → Option Bool) (B : Fin m → Fin L → Option Bool) (b : Fin L → Option Bool), let W := fun x : Fin L → Option Bool ↦ (List.ofFn x).filterMap (fun y ↦ y); let C := fun (c : Fin L) (x : Option Bool) ↦ ∑ i, if A i c = x then 0 else 1; ∀ d : ℕ, (∀ c x, C c (b c) + (if x = b c then 0 else d) ≤ C c x) → let r := ∑ j, if W (B j) = W b then 1 else 0; 1 ≤ d → (∑ j, ∑ c, C c (B j c)) = m * (∑ c, C c (b c)) + d * (m - r) → ∀ j, W (B j) ≠ W b → (∑ c, C c (B j c)) = (∑ c, C c (b c)) + d := by
  intro n m L A B b W C d h r hd eq j hj
  let base := ∑ c, C c (b c)
  let extra := fun i => if W (B i) = W b then 0 else d
  have bound (i) : base + extra i ≤ ∑ c, C c (B i c) := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c (B i c))
    rw [Finset.sum_add_distrib] at H
    apply le_trans _ H
    apply Nat.add_le_add_left
    unfold extra
    split
    · exact Nat.zero_le _
    · rename_i ne
      have ex : ∃ c, B i c ≠ b c := by
        by_contra! e
        exact ne (congrArg W (funext e))
      obtain ⟨c,hc⟩ := ex
      have q := Finset.single_le_sum (s := Finset.univ) (f := fun t => if B i t = b t then 0 else d)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      simpa only [if_neg hc] using q
  have count : (∑ i, extra i) + d*r = d*m := by
    unfold r
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, d := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : W (B i) = W b <;> simp [extra,e]
      _ = _ := by simp [mul_comm]
  have sum : (∑ i, (base + extra i)) = ∑ i, ∑ c, C c (B i c) := by
    rw [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_sub]
    unfold base
    omega
  by_contra ne
  have lt : base + extra j < ∑ c, C c (B j c) :=
    lt_of_le_of_ne (bound j) (by simpa [extra,hj,base] using Ne.symm ne)
  exact (Finset.sum_lt_sum (fun i _ => bound i) ⟨j,Finset.mem_univ _,lt⟩).ne sum
