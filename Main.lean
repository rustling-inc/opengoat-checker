import Mathlib

theorem OG.Sc78b7f0f076d4ae47ed9c9c328259202 : ∀ (n m : ℕ) (e : Fin m → Fin n × Bool ≃ Fin (2*n)), let S := fun (i : Fin m) (x : Fin (2*n) → Bool) ↦ ∀ j : Fin n, (x (e i (j,false)) ≠ x (e i (j,true))) ↔ j.val = 0; 1 ≤ n → (¬ ∃ x, ∀ i, S i x) → (∀ i, ∃ x, ∀ h, h ≠ i → S h x) → m ≤ n+1 := by
  classical
  intro n m e S hn no ex
  by_cases small : m ≤ 1
  · omega
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let I := Fin (m-2)
  let t : I → Fin m := fun i => ⟨i.val+2,by omega⟩
  choose x hx using ex
  let v := fun i p => if x i p then (1:ZMod 2) else 0
  let D := fun (i : Fin m) (j : Fin n) (w : Fin (2*n) → ZMod 2) => w (e i (j,false)) - w (e i (j,true))
  let target := fun j : Fin n => if j.val = 0 then (1:ZMod 2) else 0
  have iffD (i h : Fin m) (j : Fin n) : D h j (v i) = target j ↔ (x i (e h (j,false)) ≠ x i (e h (j,true)) ↔ j.val = 0) := by
    unfold D v target
    cases x i (e h (j,false)) <;> cases x i (e h (j,true)) <;> by_cases q : j.val = 0 <;> simp [q] <;> decide
  have good (i h : Fin m) (ne : h ≠ i) (j) := (iffD i h j).mpr (hx i h ne j)
  have bad (i) : ∃ j, D i j (v i) ≠ target j := by
    by_contra! h
    apply no
    refine ⟨x i,fun k => ?_⟩
    by_cases q : k = i
    · subst k; exact fun j => (iffD i i j).mp (h j)
    exact hx i k q
  let F := fun (u : (I → ZMod 2) × ZMod 2) (p : Fin (2*n)) => u.2 + ∑ i : I, u.1 i * (v (t i) p - v b p)
  have diff (u h j) : D h j (F u) = ∑ i : I, u.1 i * (D h j (v (t i)) - D h j (v b)) := by
    unfold D F
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have ta (i : I) : a ≠ t i := by intro h; have := congrArg Fin.val h; simp [a,t] at this
  have tb (i : I) : t i ≠ b := by intro h; have := congrArg Fin.val h; simp [b,t] at this
  have zero (u j) : D a j (F u) = 0 := by
    rw [diff]
    apply Finset.sum_eq_zero
    intro i _
    rw [good _ _ (ta i),good b a (by simp [a,b]),sub_self,mul_zero]
  let code := fun u (j : Fin n) => F u (e a (j,false))
  have inj : Function.Injective code := by
    intro u w hw
    have eq : F u = F w := by
      funext p
      obtain ⟨⟨j,r⟩,rfl⟩ := (e a).surjective p
      have z : F u (e a (j,false)) = F w (e a (j,false)) := congrFun hw j
      cases r
      · exact z
      exact (sub_eq_zero.mp (zero u j)).symm.trans (z.trans (sub_eq_zero.mp (zero w j)))
    have fst : u.1 = w.1 := by
      funext i
      obtain ⟨j,hj⟩ := bad (t i)
      have proj (y) : D (t i) j (F y) = y.1 i * (D (t i) j (v (t i)) - target j) := by
        rw [diff,Finset.sum_eq_single i]
        · rw [good b _ (tb i)]
        · intro k _ ne
          have neq : t i ≠ t k := by
            intro he
            have := congrArg Fin.val he
            exact ne (Fin.ext (by simp [t] at this; omega))
          rw [good _ _ neq,good b _ (tb i),sub_self,mul_zero]
        · simp
      exact mul_right_cancel₀ (sub_ne_zero.mpr hj) ((proj u).symm.trans ((congrArg (D (t i) j) eq).trans (proj w)))
    apply Prod.ext fst
    have z := congrFun eq (⟨0,by omega⟩ : Fin (2*n))
    simp only [F,fst] at z
    exact add_right_cancel z
  have count := Fintype.card_le_of_injective code inj
  simp [I,Fintype.card_fun,ZMod.card] at count
  rw [← pow_succ] at count
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count
  omega
