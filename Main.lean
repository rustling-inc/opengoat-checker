import Mathlib

theorem OG.S1e87b7ce1bcd1939f7c5d29bf5dc3fe7 : ∀ n k : ℕ, let h := n+1+k+1; let A := fun i j : ℕ ↦ h+(i*n+j); ∀ w : List Bool, let M := fun i j : ℕ ↦ j+1 ≤ i ∧ i+1 ≤ n ∧ w[A j i]? ≠ w[A i j]?; ∀ adj : Fin n → Fin n → Bool, (∀ i j : Fin n, w[A i.val j.val]? = some (adj i j)) → ((∃ i j, M i j) ↔ ∃ a b, adj a b ≠ adj b a) := by
  intro n k h A w M adj eq
  have swap (a b : Fin n) (lt : b < a) (ne : adj a b ≠ adj b a) : M a.val b.val := by
    refine ⟨lt,a.isLt,?_⟩
    rw [eq b a,eq a b]
    exact fun e => ne (Option.some.inj e.symm)
  constructor
  · rintro ⟨i,j,l,r,hne⟩
    let a : Fin n := ⟨i,r⟩
    let b : Fin n := ⟨j,by omega⟩
    refine ⟨b,a,fun e => hne ?_⟩
    exact (eq b a).trans ((congrArg some e).trans (eq a b).symm)
  · rintro ⟨a,b,ne⟩
    rcases lt_trichotomy a b with l|rfl|l
    · exact ⟨_,_,swap b a l ne.symm⟩
    · exact (ne rfl).elim
    · exact ⟨_,_,swap a b l ne⟩
