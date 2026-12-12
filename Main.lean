import Mathlib
import PEqualNP.Defs.ProofComplexityLin
import PEqualNP.Defs.ProofComplexity

theorem OG.S6037bc1a786d6a64328a44927e99e181 : open PEqualNP.ProofComplexity in
∀ (n : ℕ) (p : LinEq (Fin n)) (i : Fin n) (S : Finset (LinEq (Fin n))) (V : Finset (Fin n)), p.1 ⊆ V → (∀ q ∈ S, q.1 ⊆ V) → i ∈ p.1 → ∀ e ∈ (S.image (fun q => (if i ∈ q.1 then ((q.1 \ p.1) ∪ (p.1 \ q.1), if p.2 then !q.2 else q.2) else q))), e.1 ⊆ V.erase i := by
  classical
  intro n p i S V hp hS hi e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  by_cases h : i ∈ q.1
  · simp only [if_pos h, Prod.fst]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxq, hxp⟩ := Finset.mem_sdiff.mp hx
      apply Finset.mem_erase.mpr
      exact ⟨fun hxi => hxp (hxi.symm ▸ hi), hS q hq hxq⟩
    · obtain ⟨hxp, hxq⟩ := Finset.mem_sdiff.mp hx
      apply Finset.mem_erase.mpr
      exact ⟨fun hxi => hxq (hxi.symm ▸ h), hp hxp⟩
  · simp only [if_neg h]
    intro x hx
    apply Finset.mem_erase.mpr
    exact ⟨fun hxi => h (hxi ▸ hx), hS q hq hx⟩
