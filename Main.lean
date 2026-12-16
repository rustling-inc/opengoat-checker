import Mathlib

theorem OG.S0cca6410eca6c73d3bcb2c4b0c128e40 : ∀ (n : ℕ) (j : Fin n), let V := Fin n → ZMod 2; ∀ (K : Type) [Field K] (E : K ≃ V), (∀ a b, E (a + b) = E a + E b) → let L : K → ZMod 2 := fun a ↦ ∑ i, if i = j then 0 else E a i; let D : K → V := fun c i ↦ L (E.symm (fun r ↦ if r = i then 1 else 0) * c); let A : K × K × K → V × V × V := fun w ↦ (E w.1, D w.2.2, E (w.2.1 ^ 2)); (∃ S : K ≃ V, ∀ b, S b = E (b^2)) → (∃ T : K ≃ V, ∀ c, T c = D c) → ∃ B : (K × K × K) ≃ (V × V × V), ∀ w, B w = A w := by
  intro n j V K inst E h L D A s t
  obtain ⟨S,hs⟩ := s
  obtain ⟨T,ht⟩ := t
  refine ⟨Equiv.prodCongr E ((Equiv.prodComm K K).trans (Equiv.prodCongr T S)),?_⟩
  intro w
  change (E w.1,T w.2.2,S w.2.1) = _
  rw [ht,hs]
