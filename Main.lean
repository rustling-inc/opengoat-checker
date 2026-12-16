import Mathlib

theorem OG.Se7b2a6fb06a442763b03d13ec9c583b3 : ∀ (P X U L V D : Fin 3 → ℤ) (G A H : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)), X 2 = 0 → X 0 ≠ 0 ∨ X 1 ≠ 0 → A L = V → G U 0 ≠ 0 → G X 0 = 0 → G V 0 = 0 → G (A X) 2 = 0 → G (A V) 2 = 0 → G (A P) 2 ≠ 0 → G P 0 * D 0 = 0 → (D 0 = 0 → H X 0 = 0 ∧ H V 0 = 0) → H P 0 ≠ 0 → H L 0 = 0 → A X 2 = 0 → A V 2 = 0 → V 2 = 0 := by
  intro P X U L V D G A H x2 hx al gu gx gv ax av ap dp dh ph lh xa va
  by_contra v2
  obtain ⟨k,r,nk,coords⟩ : ∃ k r : Fin 3, X k ≠ 0 ∧ ∀ i : Fin 3, i = k ∨ i = r ∨ i = 2 := by
    rcases hx with h|h
    · exact ⟨0,1,h,by decide⟩
    · exact ⟨1,0,h,by decide⟩
  let c := X k * V 2
  have nc : c ≠ 0 := mul_ne_zero nk v2
  let W := fun t : Fin 3 → ℤ => c • t - (X k * t 2) • V - (V 2 * t k - t 2 * V k) • X
  have atK (t) : W t k = 0 := by simp [W,c]; ring
  have at2 (t) : W t 2 = 0 := by simp [W,c,x2]; ring
  have lin (B : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)) (j : Fin 3) (bx : B X j = 0) (bv : B V j = 0) (t) :
      B (W t) j = c * B t j := by simp only [W,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bx,bv,mul_zero,sub_zero]
  have wn : W U r ≠ 0 := by
    intro h
    have e : W U = 0 := by
      ext i
      rcases coords i with hi|hi|hi <;> subst i
      · exact atK _
      · exact h
      · exact at2 _
    have f := lin G 0 gx gv U
    rw [e,map_zero,Pi.zero_apply] at f
    exact mul_ne_zero nc gu f.symm
  have kernel (t) (ht : G t 0 = 0) : W t = 0 := by
    have eq : W U r • W t = W t r • W U := by
      ext i
      rcases coords i with hi|hi|hi <;> subst i <;> simp [atK,at2,mul_comm]
    have l := congrArg (fun z => G z 0) eq
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,lin G 0 gx gv,ht,mul_zero] at l
    have h := (mul_eq_zero.mp l.symm).resolve_right (mul_ne_zero nc gu)
    ext i
    rcases coords i with hi|hi|hi <;> subst i
    · exact atK _
    · exact h
    · exact at2 _
  have force (B : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ)) (j : Fin 3) (bx : B X j = 0) (bv : B V j = 0)
      (t) (nz : B t j ≠ 0) : W t r ≠ 0 := by
    intro h
    have e : W t = 0 := by
      ext i
      rcases coords i with hi|hi|hi <;> subst i
      · exact atK _
      · exact h
      · exact at2 _
    have f := lin B j bx bv t
    rw [e,map_zero,Pi.zero_apply] at f
    exact mul_ne_zero nc nz f.symm
  have pn := force (G.comp A) 2 ax av P ap
  have gn : G P 0 ≠ 0 := fun h => pn (by rw [kernel P h];rfl)
  obtain ⟨h1,h2⟩ := dh ((mul_eq_zero.mp dp).resolve_left gn)
  have l := force A 2 xa va L (by rw [al];exact v2)
  have eq : W L r • W P = W P r • W L := by
    ext i
    rcases coords i with hi|hi|hi <;> subst i <;> simp [atK,at2,mul_comm]
  have f := congrArg (fun z => H z 0) eq
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,lin H 0 h1 h2,lh,mul_zero] at f
  exact mul_ne_zero l (mul_ne_zero nc ph) f
