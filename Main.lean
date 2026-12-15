import Mathlib

theorem OG.S2bb2f33e6819c2a1a16e3e3635cdd8e3 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
  let A := fun X : Finset ℕ => F.filter (fun c => c.1 ⊆ X)
  let H := fun S : Finset (Finset ℕ × Option ℕ) => (S.toList.filterMap Prod.snd).toFinset
  let W := fun n : ℕ => ((fun S => A (H S))^[n]) ∅
  let Y := fun n : ℕ => (W n).image Prod.snd
  let U := fun (S : Finset (Finset ℕ × Option ℕ)) (r : Option ℕ → ℕ) =>
    S ⊆ F ∧ ∀ c ∈ S, 0 < r c.2 ∧ ∀ v ∈ c.1, some v ∈ S.image Prod.snd ∧ r (some v) < r c.2
  ∀ S r, U S r → ∀ n : ℕ, ∀ y ∈ S.image Prod.snd, r y ≤ n → y ∈ Y n := by
  classical
  intro F A H W Y U S r hu n
  have step (i : ℕ) : W (i+1) = A (H (W i)) := Function.iterate_succ_apply' _ _ _
  have mem (i : ℕ) (v : ℕ) : v ∈ H (W i) ↔ some v ∈ Y i := by
    simp [H,Y,List.mem_filterMap,Finset.mem_image]
  induction n with
  | zero =>
    intro y hy hr
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact False.elim ((Nat.not_le_of_lt (hu.2 c hc).1) hr)
  | succ n ih =>
    intro y hy hr
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨c,?_,rfl⟩
    rw [step]
    refine Finset.mem_filter.mpr ⟨hu.1 hc,?_⟩
    intro v hv
    obtain ⟨hs,lt⟩ := (hu.2 c hc).2 v hv
    exact (mem n v).mpr (ih _ hs (by omega))
