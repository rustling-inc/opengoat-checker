import Mathlib

theorem OG.Sd7e3473e386459b1f3cf7e743f28898a : ∀ (n : ℕ) (face : Fin (n + 1) → Fin 3 → Bool → Fin (n + 1)) (i0 c0 : Fin (n + 1)), (∀ (k : Fin 3) (b : Bool), face i0 k b = c0) → ((∃ (p q : Fin (n + 1) → Fin 3) (r s : Fin (n + 1) → Bool), (∀ i : Fin (n + 1), p i ≠ q i) ∧ Function.Bijective (fun i : Fin (n + 1) => face i (p i) (r i)) ∧ Function.Bijective (fun i : Fin (n + 1) => face i (p i) (!(r i))) ∧ Function.Bijective (fun i : Fin (n + 1) => face i (q i) (s i)) ∧ Function.Bijective (fun i : Fin (n + 1) => face i (q i) (!(s i)))) ↔ (∃ (p q : {i : Fin (n + 1) // i ≠ i0} → Fin 3) (r s : {i : Fin (n + 1) // i ≠ i0} → Bool), (∀ i : {i : Fin (n + 1) // i ≠ i0}, p i ≠ q i ∧ face i.1 (p i) (r i) ≠ c0 ∧ face i.1 (p i) (!(r i)) ≠ c0 ∧ face i.1 (q i) (s i) ≠ c0 ∧ face i.1 (q i) (!(s i)) ≠ c0) ∧ Function.Injective (fun i : {i : Fin (n + 1) // i ≠ i0} => face i.1 (p i) (r i)) ∧ Function.Injective (fun i : {i : Fin (n + 1) // i ≠ i0} => face i.1 (p i) (!(r i))) ∧ Function.Injective (fun i : {i : Fin (n + 1) // i ≠ i0} => face i.1 (q i) (s i)) ∧ Function.Injective (fun i : {i : Fin (n + 1) // i ≠ i0} => face i.1 (q i) (!(s i))))) := by
  intro n face i0 c0 mono
  let I := {i : Fin (n+1) // i ≠ i0}
  constructor
  · rintro ⟨p,q,r,s,neq,h1,h2,h3,h4⟩
    have avoid (f : Fin (n+1) → Fin (n+1)) (h : Function.Bijective f)
        (he : f i0 = c0) (i : I) : f i.val ≠ c0 :=
      fun hx => i.property (h.1 (hx.trans he.symm))
    refine ⟨fun i => p i.val, fun i => q i.val, fun i => r i.val, fun i => s i.val, ?_,
      fun _ _ h => Subtype.ext (h1.1 h), fun _ _ h => Subtype.ext (h2.1 h),
      fun _ _ h => Subtype.ext (h3.1 h), fun _ _ h => Subtype.ext (h4.1 h)⟩
    intro i
    exact ⟨neq _, avoid _ h1 (mono _ _) i, avoid _ h2 (mono _ _) i,
      avoid _ h3 (mono _ _) i, avoid _ h4 (mono _ _) i⟩
  · rintro ⟨p,q,r,s,good,h1,h2,h3,h4⟩
    let extF {α : Type} (f : I → α) (a : α) (i : Fin (n+1)) :=
      if h : i ≠ i0 then f ⟨i,h⟩ else a
    have complete (f : I → Fin (n+1)) (hf : Function.Injective f)
        (ha : ∀ i, f i ≠ c0) (g : Fin (n+1) → Fin (n+1))
        (hg : g i0 = c0) (he : ∀ i : I, g i.val = f i) : Function.Bijective g := by
      apply Finite.injective_iff_bijective.mp
      intro i j hij
      by_cases hi : i = i0
      · subst i
        by_contra hn
        exact ha ⟨j,Ne.symm hn⟩ ((he ⟨j,Ne.symm hn⟩).symm.trans (hij.symm.trans hg))
      by_cases hj : j = i0
      · subst j
        exact (ha ⟨i,hi⟩ ((he ⟨i,hi⟩).symm.trans (hij.trans hg))).elim
      exact congrArg Subtype.val (hf ((he ⟨i,hi⟩).symm.trans (hij.trans (he ⟨j,hj⟩))))
    refine ⟨extF p 0, extF q 1, extF r false, extF s false, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i0
      · subst i; simp [extF]
      · simpa [extF,hi] using (good ⟨i,hi⟩).1
    · exact complete _ h1 (fun i => (good i).2.1) _ (mono _ _) (by intro i; simp [extF,i.property])
    · exact complete _ h2 (fun i => (good i).2.2.1) _ (mono _ _) (by intro i; simp [extF,i.property])
    · exact complete _ h3 (fun i => (good i).2.2.2.1) _ (mono _ _) (by intro i; simp [extF,i.property])
    · exact complete _ h4 (fun i => (good i).2.2.2.2) _ (mono _ _) (by intro i; simp [extF,i.property])
