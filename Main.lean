import Mathlib

theorem OG.Se6e76a47fd9fed5f81b78cb84ae22e2d : ∀ (n r : ℕ) (p : Fin n → Fin r), ((∀ i, ∃ u, p u = i) ∧ (∀ u i, i ≤ p u → ∃ v, v ≤ u ∧ p v = i)) → ∃ f : Fin r → Fin n, (∀ i j, f i ≤ f j ↔ i ≤ j) ∧ (∀ i u, f i = u ↔ p u = i ∧ ∀ v, p v = i → u ≤ v) := by
  classical
  intro n r p h
  have least (i : Fin r) : ∃ u, p u = i ∧ ∀ v, p v = i → u ≤ v := by
    let A := Finset.univ.filter fun v => p v = i
    obtain ⟨v,hv⟩ := h.1 i
    have ne : A.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    exact ⟨A.min' ne,(Finset.mem_filter.mp (A.min'_mem ne)).2,fun w hw => A.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)⟩
  choose f hf using least
  have mono : Monotone f := by
    intro i j le
    obtain ⟨u,hu,eq⟩ := h.2 (f j) i (by rwa [(hf j).1])
    exact ((hf i).2 u eq).trans hu
  refine ⟨f,fun i j => ⟨fun le => ?_,fun le => mono le⟩,fun i u => ⟨fun e => e ▸ hf i,fun hu => le_antisymm ((hf i).2 u hu.1) (hu.2 _ (hf i).1)⟩⟩
  by_contra! l
  have e := le_antisymm le (mono l.le)
  exact l.ne ((hf j).1.symm.trans ((congrArg p e.symm).trans (hf i).1))
