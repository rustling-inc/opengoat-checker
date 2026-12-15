import Mathlib

theorem OG.Sf9d9af124cf112af62f5e8e23c6ff5c4 : let I := Fin 3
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
∀ (S K : I → T) (P : T) (z : U) (v : F) (w : I → U), profile S K P z → aligned S K v w →
  ∀ x : U, S 2 x = z → ∃ a : ℚ, a ≠ 0 ∧ x = a • z := by
  intro I U T F axis profile aligned diag S K P z v w hp hv x hx
  obtain ⟨nz,ax,aa,ab⟩ := hp
  have ds (j : I) : diag P (S j) := by
    let H := S j
    let k := fun i => K i z
    have a : ∀ i, axis (P (k i)) i := ax
    have b : ∀ i, axis (P (H (k i))) i := fun i => aa i j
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
  have sur : Function.Surjective P := by
    intro y
    refine ⟨∑ i, (y i / P (K i z) i) • K i z,?_⟩
    ext j
    rw [map_sum]
    change (∑ i, P ((y i / P (K i z) i) • K i z) : I → ℚ) j = _
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [map_smul]
      exact div_mul_cancel₀ _ ((ax j j).mpr rfl)
    · intro i _ ne
      rw [map_smul]
      change _ * P (K i z) j = 0
      rw [show P (K i z) j = 0 from not_ne_iff.mp (fun h => ne.symm ((ax i j).mp h)),mul_zero]
    · simp
  have inj := (LinearMap.injective_iff_surjective (f := P)).mpr sur
  have rel (c : I) : v z * P (S 2 z) c = v (S 2 z) * P z c := by
    obtain ⟨i,ne⟩ := exists_ne c
    obtain ⟨d,nd,hd⟩ := ds i c
    have f (u : U) (hu : axis (P (K i u)) i) : d * P u c = v u * P (w i) c := by
      rw [← hd,hv,map_add,map_smul]
      change P (K i u) c + v u * P (w i) c = _
      rw [show P (K i u) c = 0 from not_ne_iff.mp (fun h => ne.symm ((hu c).mp h)),zero_add]
    apply mul_left_cancel₀ nd
    linear_combination v z * f (S 2 z) (ab i) - v (S 2 z) * f z (ax i)
  have vn : v z ≠ 0 := by
    obtain ⟨d,nd,hd⟩ := ds 0 1
    intro he
    have e := hd z
    rw [hv,he,zero_smul,add_zero] at e
    exact (by decide : (1:I) ≠ 0) ((ax 0 1).mp (e.symm ▸ mul_ne_zero nd (nz 1)))
  have sn : v (S 2 z) ≠ 0 := by
    obtain ⟨d,nd,hd⟩ := ds 2 0
    intro he
    have e := rel 0
    rw [he,zero_mul,hd] at e
    exact mul_ne_zero vn (mul_ne_zero nd (nz 0)) e
  refine ⟨v z / v (S 2 z),div_ne_zero vn sn,inj ?_⟩
  ext c
  rw [map_smul]
  change P x c = v z / v (S 2 z) * P z c
  obtain ⟨d,nd,hd⟩ := ds 2 c
  have e := hd x
  rw [hx] at e
  have q := rel c
  rw [hd, e] at q
  rw [div_mul_eq_mul_div,eq_div_iff sn]
  apply mul_left_cancel₀ nd
  rw [e]
  linear_combination -q
