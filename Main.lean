import Mathlib

theorem OG.S7f7c2d98c1b58c1231e587826964e885 : let I := Fin 3
let U := I → ℚ
let T := U →ₗ[ℚ] U
let F := U →ₗ[ℚ] ℚ
let axis := fun (u : U) (i : I) => ∀ c, u c ≠ 0 ↔ c = i
let profile := fun (S K : I → T) (P : T) (z : U) =>
  (∀ c : I, P z c ≠ 0) ∧
  (∀ i : I, axis (P (K i z)) i) ∧
  (∀ i j : I, axis (P (S j (K i z))) i) ∧
  (∀ i : I, axis (P (K i (S 2 z))) i)
let aligned := fun (S K : I → T) (v : F) (w : I → U) =>
  ∀ i : I, ∀ u : U, S i u = K i u + v u • w i
let diag := fun (P H : T) => ∀ c : I, ∃ d : ℚ, d ≠ 0 ∧ ∀ u : U, P (H u) c = d * P u c
∀ (P H : T) (k : I → U), (∀ i, axis (P (k i)) i) → (∀ i, axis (P (H (k i))) i) → diag P H := by
  intro I U T F axis profile aligned diag P H k a b
  unfold U at *
  have off (i j : I) (h : j ≠ i) : P (k i) j = 0 := by
    by_contra hn
    exact h ((a i j).mp hn)
  have li : LinearIndependent ℚ k := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have e := congrArg (fun v : U => P v j) hg
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,Pi.zero_apply] at e
    change (∑ i, g i • P (k i) : I → ℚ) j = 0 at e
    rw [Finset.sum_apply,Finset.sum_eq_single j] at e
    · exact (mul_eq_zero.mp e).resolve_right ((a j j).mpr rfl)
    · intro i _ ne
      change g i * P (k i) j = 0
      rw [off i j ne.symm,mul_zero]
    · simp
  have span : Submodule.span ℚ (Set.range k) = ⊤ := li.span_eq_top_of_card_eq_finrank (by simp [I])
  intro c
  let d := P (H (k c)) c / P (k c) c
  refine ⟨d,div_ne_zero ((b c c).mpr rfl) ((a c c).mpr rfl),?_⟩
  intro u
  have hu : u ∈ Submodule.span ℚ (Set.range k) := by rw [span]; trivial
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    by_cases h : c = i
    · subst i
      exact (div_mul_cancel₀ _ ((a c c).mpr rfl)).symm
    rw [off i c h,mul_zero]
    exact not_ne_iff.mp (fun hn => h ((b i c).mp hn))
  | zero => simp [U]
  | add x y _ _ hx hy => simp [U,map_add,hx,hy,mul_add]
  | smul r x _ hx => simp [U,map_smul,hx,mul_left_comm]
