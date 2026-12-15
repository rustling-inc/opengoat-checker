import Mathlib

theorem OG.Sf6e323c0017163e41a743f04fc7b3165 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
  let A := fun X : Finset ℕ => F.filter (fun c => c.1 ⊆ X)
  let H := fun S : Finset (Finset ℕ × Option ℕ) => (S.toList.filterMap Prod.snd).toFinset
  let W := fun n : ℕ => ((fun S => A (H S))^[n]) ∅
  let Y := fun n : ℕ => (W n).image Prod.snd
  let L := fun p : Option ℕ → ℕ => ∀ c ∈ F, p c.2 ≤ 1 ∨ ∃ v ∈ c.1, p c.2 ≤ p (some v) + 1
  ∀ p, L p → ∀ n : ℕ, ∀ y ∈ Y n, p y ≤ n := by
  intro F A H W Y L p hp n
  induction n with
  | zero => simp [Y,W]
  | succ n ih =>
    intro y hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    have eq : W (n+1) = A (H (W n)) := Function.iterate_succ_apply' _ _ _
    rw [eq] at hc
    obtain ⟨cf,sub⟩ := Finset.mem_filter.mp hc
    rcases hp c cf with h|⟨v,hv,h⟩
    · omega
    obtain ⟨d,hd,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp (sub hv))
    exact h.trans (Nat.add_le_add_right (ih _ (Finset.mem_image.mpr ⟨d,Finset.mem_toList.mp hd,he⟩)) 1)
