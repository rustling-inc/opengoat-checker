import Mathlib
import PEqualNP.Defs.ApproximateDegree
import PEqualNP.Defs.Base

theorem OG.Sd77ba3dc3b9e0fe03429e771b7ad4d14 : ∀ (n d : ℕ) (A : Finset (Fin n → Bool)) (w : (Fin n → Bool) → ℚ) (c : Finset (Fin n) → ℚ), PEqualNP.Library.MultilinearDegreeLE n c d → (∀ S : Finset (Fin n), S.card ≤ d → Finset.sum (A.filter (fun x => ∀ i : Fin n, i ∈ S → x i = true)) w = 0) → Finset.sum A (fun x => w x * PEqualNP.Library.multilinearEval n c x) = 0 := by
  intro n d A w c degree vanish
  simp only [PEqualNP.Library.multilinearEval,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S _
  rw [← Finset.sum_filter,← Finset.sum_mul]
  rcases le_or_gt S.card d with h|h
  · rw [vanish S h,zero_mul]
  · rw [degree S h,mul_zero]
