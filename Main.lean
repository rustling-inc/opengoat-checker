import Mathlib

theorem OG.S15d5b0dc8cce4fa4a44ce0beed80f551 : ∀ (n k D : ℕ) (m : Fin n → Fin k → Fin 2) (d : Fin n → Fin k → ℕ), (∃ s : Fin n → Fin k → ℕ, (∀ (j : Fin n) (r1 r2 : Fin k), r1 < r2 → s j r1 + d j r1 ≤ s j r2) ∧ (∀ (j1 j2 : Fin n) (r1 r2 : Fin k), (j1 ≠ j2 ∨ r1 ≠ r2) → m j1 r1 = m j2 r2 → s j1 r1 + d j1 r1 ≤ s j2 r2 ∨ s j2 r2 + d j2 r2 ≤ s j1 r1) ∧ (∀ (j : Fin n) (r : Fin k), s j r + d j r ≤ D)) ↔ (∃ s : Fin n → Fin k → ℕ, (∀ (j : Fin n) (r1 r2 : Fin k), r1 < r2 → s j r1 + d j r1.rev ≤ s j r2) ∧ (∀ (j1 j2 : Fin n) (r1 r2 : Fin k), (j1 ≠ j2 ∨ r1 ≠ r2) → m j1 r1.rev = m j2 r2.rev → s j1 r1 + d j1 r1.rev ≤ s j2 r2 ∨ s j2 r2 + d j2 r2.rev ≤ s j1 r1) ∧ (∀ (j : Fin n) (r : Fin k), s j r + d j r.rev ≤ D)) := by
  intro n k D m d
  let sched := fun (M : Fin n → Fin k → Fin 2) (t : Fin n → Fin k → ℕ) =>
    ∃ s : Fin n → Fin k → ℕ, (∀ (j : Fin n) (r1 r2 : Fin k), r1 < r2 → s j r1 + t j r1 ≤ s j r2) ∧
    (∀ (j1 j2 : Fin n) (r1 r2 : Fin k), (j1 ≠ j2 ∨ r1 ≠ r2) → M j1 r1 = M j2 r2 →
    s j1 r1 + t j1 r1 ≤ s j2 r2 ∨ s j2 r2 + t j2 r2 ≤ s j1 r1) ∧ (∀ j r, s j r + t j r ≤ D)
  have rev (M t) : sched M t → sched (fun j r => M j r.rev) (fun j r => t j r.rev) := by
    rintro ⟨s,order,dis,cap⟩
    refine ⟨fun j r => D - (s j r.rev + t j r.rev),?_,?_,?_⟩
    · intro j a b h
      have e := order j b.rev a.rev (by simpa)
      have := cap j a.rev
      dsimp only
      omega
    · intro i j a b ne eq
      have n : i ≠ j ∨ a.rev ≠ b.rev := ne.imp_right (fun h q => h (by simpa using congrArg Fin.rev q))
      have e := dis i j a.rev b.rev n eq
      have hi := cap i a.rev
      have hj := cap j b.rev
      dsimp only
      omega
    · intro j r
      have := cap j r.rev
      dsimp only
      omega
  change sched m d ↔ sched (fun j r => m j r.rev) (fun j r => d j r.rev)
  exact ⟨rev m d,fun h => by simpa using rev _ _ h⟩
