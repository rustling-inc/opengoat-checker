import Mathlib

theorem OG.S21cbb1818c382d7a072871dcaac15a44 : ∀ (B A : Type) (n : ℕ) (d : Fin n → B) (v : Fin n → A) (m : A → A → A → A), (∀ x y, m x x y = x ∧ m x y x = x ∧ m y x x = x) → ∀ R : (B → A) → Prop, (∀ p q r, R p → R q → R r → R (fun b ↦ m (p b) (q b) (r b))) → (∃ p, R p) → (∀ i j, ∃ p, R p ∧ p (d i) = v i ∧ p (d j) = v j) → ∃ p, R p ∧ ∀ i, p (d i) = v i := by
  classical
  intro B A n d v m laws R closed has pair
  have build (s : Finset (Fin n)) : ∃ p, R p ∧ ∀ i ∈ s, p (d i) = v i := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases small : s.card ≤ 1
      · by_cases emp : s.Nonempty
        · obtain ⟨i,hi⟩ := emp
          obtain ⟨p,hp,e,_⟩ := pair i i
          exact ⟨p,hp,fun j hj => by rw [Finset.card_le_one.mp small j hj i hi];exact e⟩
        obtain ⟨p,hp⟩ := has
        exact ⟨p,hp,fun i hi => (emp ⟨i,hi⟩).elim⟩
      obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
      obtain ⟨p,hp,ep⟩ := ih _ (Finset.erase_ssubset hi)
      obtain ⟨q,hq,eq⟩ := ih _ (Finset.erase_ssubset hj)
      obtain ⟨r,hr,ri,rj⟩ := pair i j
      refine ⟨_,closed p q r hp hq hr,?_⟩
      intro k hk
      by_cases a : k = i
      · subst k
        rw [eq i (Finset.mem_erase.mpr ⟨ne,hi⟩),ri]
        exact (laws _ _).2.2
      rw [ep k (Finset.mem_erase.mpr ⟨a,hk⟩)]
      by_cases b : k = j
      · subst k
        rw [rj]
        exact (laws _ _).2.1
      rw [eq k (Finset.mem_erase.mpr ⟨b,hk⟩)]
      exact (laws _ _).1
  obtain ⟨p,hp,h⟩ := build Finset.univ
  exact ⟨p,hp,fun i => h i (Finset.mem_univ _)⟩
