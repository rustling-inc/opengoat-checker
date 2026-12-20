import Mathlib

theorem OG.S96813d1594fde97d8b886c7ff939a5af : ∀ n k : ℕ, let h := n+1+k+1; let A := fun i j : ℕ ↦ h+(i*n+j); let B := fun i : ℕ ↦ A i i :: (List.range i).flatMap (fun t ↦ [A t i,A i t]); ∀ i : ℕ, i+1 ≤ n → let p := (List.range i).flatMap B ++ [A i i]; p.length = i*i+1 ∧ ∃ q : List ℕ, (List.range n).flatMap B = p ++ q := by
  intro n k h A B i hi p
  have count (a : ℕ) (f : ℕ → List ℕ) (hf : ∀ j, (f j).length = 2) :
      ((List.range a).flatMap f).length = 2*a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih]
      simp [hf]; omega
  have size (a : ℕ) : ((List.range a).flatMap B).length = a*a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih]
      have e : (B a).length = 2*a+1 := by
        unfold B
        rw [List.length_cons,count a _ (fun j => rfl)]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,e]
      ring
  constructor
  · simp [p,size]
  · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hi
    rw [hq,List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append]
    refine ⟨((List.range i).flatMap (fun t => [A t i,A i t])) ++ ((List.range q).map ((i+1) + ·)).flatMap B,?_⟩
    simp [p,B,List.append_assoc,add_comm]
