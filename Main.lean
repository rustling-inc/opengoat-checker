import Mathlib

theorem OG.S4f90d5f8d12feedf27b386e9dc8564e6 : ∀ (n m D : ℕ) (p : Fin n → ℕ), (∀ i : Fin n, 0 < p i) → ((∃ f : Fin n → Fin m, ∀ k : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => f i = k)).sum p ≤ D) ↔ (∃ g : Fin (n + 1) → Fin (m + 1), ∀ k : Fin (m + 1), ((Finset.univ : Finset (Fin (n + 1))).filter (fun i : Fin (n + 1) => g i = k)).sum (fun i : Fin (n + 1) => if h : i.val < n then p ⟨i.val, h⟩ else D) ≤ D)) := by
  intro n m D p hp
  let w : Fin (n+1) → ℕ := fun i => if h : i.val < n then p ⟨i.val,h⟩ else D
  have split (g : Fin (n+1) → Fin (m+1)) (k : Fin (m+1)) :
      (Finset.univ.filter fun i => g i = k).sum w =
      (∑ i : Fin n, if g i.castSucc = k then p i else 0) + (if g (Fin.last n) = k then D else 0) := by
    rw [Finset.sum_filter,Fin.sum_univ_castSucc]
    simp [w]
  constructor
  · rintro ⟨f,h⟩
    let g : Fin (n+1) → Fin (m+1) := Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)
    refine ⟨g,fun k => ?_⟩
    change (Finset.univ.filter fun i => g i = k).sum w ≤ D
    rw [split]
    cases k using Fin.lastCases with
    | last => simp [g]
    | cast k => simpa [g,Finset.sum_filter,show Fin.last m ≠ k.castSucc from Ne.symm (Fin.castSucc_ne_last k)] using h k
  · rintro ⟨g,h⟩
    let a := g (Fin.last n)
    have spare (i : Fin n) : g i.castSucc ≠ a := by
      intro he
      have ha := h a
      change (Finset.univ.filter fun i => g i = a).sum w ≤ D at ha
      rw [split,ite_eq_left (show g (Fin.last n) = a from rfl)] at ha
      have le : (if g i.castSucc = a then p i else 0) ≤ ∑ j : Fin n, if g j.castSucc = a then p j else 0 :=
        Finset.single_le_sum (f := fun j : Fin n => if g j.castSucc = a then p j else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [ite_eq_left he] at le
      have := hp i
      omega
    let s := Equiv.swap a (Fin.last m)
    have ns (i : Fin n) : s (g i.castSucc) ≠ Fin.last m := fun e => spare i (s.injective (e.trans (by simp [s])))
    let f := fun i : Fin n => Fin.castPred (s (g i.castSucc)) (ns i)
    have eq (i : Fin n) : (f i).castSucc = s (g i.castSucc) := by ext; rfl
    refine ⟨f,fun k => ?_⟩
    have hk := h (s.symm k.castSucc)
    change (Finset.univ.filter fun i => g i = s.symm k.castSucc).sum w ≤ D at hk
    rw [split] at hk
    rw [Finset.sum_filter]
    refine le_trans (le_of_eq ?_) (le_trans (Nat.le_add_right _ _) hk)
    apply Finset.sum_congr rfl
    intro i _
    have iff : f i = k ↔ g i.castSucc = s.symm k.castSucc := by
      rw [← s.apply_eq_iff_eq_symm_apply,← eq,Fin.castSucc_inj]
    simp only [iff]
