import Mathlib

theorem OG.S6a7338e8c02bc1d643fff52618151e5b : let lexLe := fun (a b : List Bool) => a = b ∨ ∃ j : ℕ, j < a.length ∧ (∀ k : ℕ, k < j → a.getD k false = b.getD k false) ∧ a.getD j false = false ∧ b.getD j false = true; ∀ (d p : ℕ) (Feas : List Bool → Prop) (wMax : List Bool) (prune : ℕ → Finset (List Bool) → Finset (List Bool)) (A : ℕ → Finset (List Bool)), 1 ≤ p → wMax.length = d → (∀ u : List Bool, u.length ≤ d → (Feas u ↔ lexLe u (wMax.take u.length))) → (∀ k C, prune k C ⊆ C) → (∀ k C, (prune k C).card ≤ p) → (∀ k C u, u ∈ C → Feas u → (∀ v ∈ C, Feas v → lexLe v u) → u ∈ prune k C) → A 0 = {[]} → (∀ k, A (k+1) = prune k ((A k).biUnion fun u => {u ++ [false], u ++ [true]})) → (∀ k, ∀ u ∈ A k, u.length = k) ∧ (∀ k, (A k).card ≤ p) ∧ (∀ k ≤ d, wMax.take k ∈ A k ∧ ∀ v : List Bool, v.length = k → Feas v → lexLe v (wMax.take k)) ∧ 1 + ∑ k ∈ Finset.range d, ((A k).biUnion fun u => {u ++ [false], u ++ [true]}).card ≤ 1 + 2 * p * d := by
  intro lexLe d p Feas w prune A hp hw feas sub cap keep start step
  let C := fun k => (A k).biUnion fun u => {u ++ [false], u ++ [true]}
  have lenC (k) (ih : ∀ u ∈ A k, u.length = k) : ∀ v ∈ C k, v.length = k+1 := by
    intro v hv
    obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp [ih u hu]
  have len (k) : ∀ u ∈ A k, u.length = k := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [step]
      exact fun u hu => lenC k ih u (sub k _ hu)
  have size (k) : (A k).card ≤ p := by
    cases k with
    | zero => simpa [start]
    | succ k => rw [step]; exact cap _ _
  have top (k) (hk : k ≤ d) (v : List Bool) (hv : v.length = k) (h : Feas v) : lexLe v (w.take k) := by
    simpa [hv] using (feas v (by omega)).mp h
  refine ⟨len,size,fun k hk => ⟨?_,top k hk⟩,?_⟩
  · induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [step]
      have h : w.take (k+1) ∈ C k := by
        refine Finset.mem_biUnion.mpr ⟨w.take k,ih (by omega),?_⟩
        rw [List.take_succ_eq_append_getElem (by omega : k < w.length)]
        cases w[k] <;> simp
      apply keep k (C k) _ h
      · have l := lenC k (len k) _ h
        apply (feas _ (by omega : (w.take (k+1)).length ≤ d)).mpr
        rw [l]
        exact Or.inl rfl
      · exact fun v hv => top _ hk v (lenC k (len k) v hv)
  · apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _k ∈ Finset.range d, 2*p := by
        apply Finset.sum_le_sum
        intro k _
        refine Finset.card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _u ∈ A k, 2 := by
            apply Finset.sum_le_sum
            intro u _
            exact (Finset.card_insert_le _ _).trans (by simp)
          _ ≤ 2*p := by simpa [mul_comm] using Nat.mul_le_mul_left 2 (size k)
      _ = _ := by simp [mul_comm]
