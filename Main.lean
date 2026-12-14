import Mathlib

theorem OG.Sa04f3097ae901c43168ae4c5815949d1 : ∀ (B L : ℕ), 2 ≤ B → (∀ d : Fin L → Fin B, (Finset.univ : Finset (Fin L)).sum (fun j : Fin L => (d j).1 * B ^ j.1) < B ^ L) ∧ (∀ m : ℕ, m < B ^ L → ∃! d : Fin L → Fin B, (Finset.univ : Finset (Fin L)).sum (fun j : Fin L => (d j).1 * B ^ j.1) = m) := by
  intro B L hB
  have hb : 0 < B := by omega
  induction L with
  | zero =>
    constructor
    · simp
    · intro m hm
      simp only [pow_zero] at hm
      exact ⟨Fin.elim0, by simp [show m = 0 by omega], fun d _ => funext (fun i => Fin.elim0 i)⟩
  | succ L ih =>
    let val := fun d : Fin L → Fin B => ∑ i, (d i).val * B ^ i.val
    have splitD (d : Fin (L+1) → Fin B) :
        (∑ i, (d i).val * B ^ i.val) = (d 0).val + B * val (fun i => d i.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, val, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [pow_succ']
    constructor
    · intro d
      rw [splitD]
      have hh : val (fun i => d i.succ) + 1 ≤ B^L := ih.1 _
      have h := Nat.mul_le_mul_left B hh
      rw [mul_add,mul_one] at h
      omega
    · intro m hm
      have hm' : m / B < B^L := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
      obtain ⟨d,hd,hu⟩ := ih.2 _ hm'
      let a : Fin B := ⟨m % B, Nat.mod_lt m hb⟩
      refine ⟨Fin.cons a d, ?_, ?_⟩
      · dsimp only
        rw [splitD]
        change val d = m / B at hd
        simpa [a,hd] using Nat.mod_add_div m B
      · intro e he
        rw [splitD] at he
        have h0 : e 0 = a := by
          apply Fin.ext
          change (e 0).val = m % B
          rw [← he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e 0).isLt]
        have ht : val (fun i => e i.succ) = m / B := by
          rw [← he, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (e 0).isLt, zero_add]
        funext i
        refine Fin.cases (by simpa using h0) (fun j => ?_) i
        simpa using congrFun (hu _ ht) j
