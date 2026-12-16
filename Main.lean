import Mathlib

theorem OG.Sd3b82a49aa91e1049441b1c6946ef144 : ∀ (K : Type) [Field K] (g : K), g ≠ 0 → ∀ L : K → ZMod 2, (∀ x y, L (x+y) = L x + L y) → ∀ a b : K, let f := fun z : K × K × K => L (a*z.1) + L (b*z.2.1); ∀ u v, f (u+v) = f u + f v := by
  intro K inst g ng L h a b f u v
  simp only [f,Prod.fst_add,Prod.snd_add,mul_add,h]
  ac_rfl
