import Mathlib

theorem OG.S5530590491ea45f0dcd035c9e0b9759c : ∀ (M : Finset (Finset ℕ)) (V : Finset ℕ) (C : Finset (Finset ℕ)) (k : ℕ),
  let p := fun Y : Finset ℕ => Y ∩ V
  let f := fun (S : Finset (Finset ℕ)) (X : Finset ℕ) => S.filter (fun Y => p Y = X)
  let safe := fun S : Finset (Finset ℕ) => S ⊆ M ∧ ∀ D : Finset (Finset ℕ), D ⊆ S → D.card ≤ k → C ⊆ (S \ D).image p
  let minimal := fun S : Finset (Finset ℕ) => safe S ∧ ∀ T, T ⊆ S → safe T → S ⊆ T
  ∀ S, minimal S → S.card = C.card * (k + 1) := by
  classical
  intro M V C k p f safe minimal S hs
  have large (x) (hx : x ∈ C) : k+1 ≤ (f S x).card := by
    by_contra! h
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (hs.1.2 (f S x) (Finset.filter_subset _ _) (by omega) hx)
    obtain ⟨ys,yn⟩ := Finset.mem_sdiff.mp hy
    exact yn (Finset.mem_filter.mpr ⟨ys,eq⟩)
  have ex (x : Finset ℕ) (hx : x ∈ C) := Finset.exists_subset_card_eq (large x hx)
  choose! g sub card using ex
  have prop (x) (hx : x ∈ C) (y) (hy : y ∈ g x) : y ∈ S ∧ p y = x := Finset.mem_filter.mp (sub x hx hy)
  have le : C.biUnion g ⊆ S := by
    intro y hy
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hy
    exact (prop x hx y h).1
  have eq : S = C.biUnion g := by
    refine Finset.Subset.antisymm (hs.2 _ le ⟨le.trans hs.1.1,?_⟩) le
    intro D _ hd x hx
    have ns : ¬ g x ⊆ D := fun h => by have := Finset.card_le_card h; rw [card x hx] at this; omega
    obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp ns
    exact Finset.mem_image.mpr ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,hy⟩,hn⟩,(prop x hx y hy).2⟩
  rw [eq,Finset.card_biUnion]
  · rw [Finset.sum_congr rfl card, Finset.sum_const,smul_eq_mul]
  · intro x hx z hz ne
    exact Finset.disjoint_left.mpr fun y h1 h2 => ne ((prop x hx y h1).2.symm.trans (prop z hz y h2).2)
