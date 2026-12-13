import Mathlib

theorem OG.S3a0f0d3864961c945f2d972dfc28ed47 : ¬ (∀ (m n : ℕ) (X : Matrix (Fin 3) (Fin m) ℤ) (Y : Matrix (Fin 3) (Fin n) ℤ) (A : Fin 3 → Matrix (Fin m) (Fin m) ℤ) (B : Fin 3 → Matrix (Fin n) (Fin n) ℤ),
let dep := fun {r : ℕ} (M : Matrix (Fin 3) (Fin r) ℤ) (i j : Fin 3) => ∀ k l, M i k * M j l = M i l * M j k
(∀ i, (∃ k, X i k ≠ 0) ∧ (∃ k, Y i k ≠ 0)) →
dep X 1 2 →
(∀ a i j, dep (Y * B a - Y) i j) →
(∀ a i j, dep (X * A a - X) i j) →
(∀ i k l, (X * A 0) i k * (Y * B 0) i l = 0) →
(∀ a : Fin 3, a ≠ 0 → ∀ i, (∃ k l, (X * A a) i k * (Y * B a) i l ≠ 0) ↔ a = i) →
∃ a : Fin 3, a ≠ 0 ∧ (¬ ∀ i j, dep (X * A a - X * A 0) i j) ∧ (¬ ∀ i j, dep (Y * B a - Y * B 0) i j)) := by
  intro h
  let X : Matrix (Fin 3) (Fin 2) ℤ := !![0,1; 1,0; 1,0]
  let Y : Matrix (Fin 3) (Fin 2) ℤ := !![1,1; 1,0; 0,1]
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
    ![!![0,0; 1,1], !![1,1; 0,0], !![1,1; 0,0]]
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
    ![!![1,0; -1,0], !![1,0; 0,0], !![0,0; 0,1]]
  obtain ⟨a, _, bad, _⟩ := h 2 2 X Y A B (by simp [X,Y,Fin.forall_fin_succ,Fin.exists_fin_succ])
    (by simp [X,Fin.forall_fin_succ]) (by simp [Y,B,Fin.forall_fin_succ]) (by simp [X,A,Fin.forall_fin_succ])
    (by simp [X,Y,A,B,Fin.forall_fin_succ,Matrix.mul_apply,Fin.sum_univ_two]) (by simp [X,Y,A,B,Fin.forall_fin_succ,Fin.exists_fin_succ,Matrix.mul_apply,Fin.sum_univ_two])
  apply bad
  fin_cases a <;>
  simp [X,A,Fin.forall_fin_succ]
