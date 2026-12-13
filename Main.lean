import Mathlib
import OG.Sb3262ca00162d65a7cf8bf072ef1b4a4
import OG.Sba2a364df885d2e5f604f0f6f765c2a7
theorem OG.S476c2ede5c3a80fd279eedf813367e25 : ∃ k0 : ℕ, ∀ (α : Type) [LinearOrder α] (k n S : ℕ) (a0 a1 : α) (val : Fin S → (Fin n × Fin n → Bool) → α) (out : Fin S), a0 ≤ a1 → k0 ≤ k → k ^ 5 ≤ n → (∀ g : Fin S, (∃ v : Fin n × Fin n, ∀ p, val g p = if p v then a1 else a0) ∨ (∃ c : α, ∀ p, val g p = c) ∨ (∃ (i j : Fin S) (op : α → α → α), i.val < g.val ∧ j.val < g.val ∧ (∀ x₁ x₂ y₁ y₂ : α, x₁ ≤ x₂ → y₁ ≤ y₂ → op x₁ y₁ ≤ op x₂ y₂) ∧ ∀ p, val g p = op (val i p) (val j p))) → (∀ p q : Fin n × Fin n → Bool, (∀ u v : Fin n, p (u,v) = p (v,u) ∧ p (u,u) = false) → (∀ u v : Fin n, q (u,v) = q (v,u) ∧ q (u,u) = false) → (∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j : Fin k, i ≠ j → p (f i, f j) = true) → (∃ col : Fin n → Fin (k - 1), ∀ u v : Fin n, u ≠ v → q (u, v) = true → col u ≠ col v) → val out q < val out p) → 2 ^ Nat.sqrt k ≤ 2 * S + 1 := by
  obtain ⟨K, floor⟩ := OG.Sba2a364df885d2e5f604f0f6f765c2a7
  refine ⟨max 2 K, ?_⟩
  intro α inst k n S a0 a1 val out ha hk hn gates sep
  have hk2 : 2 ≤ k := by omega
  have hkn : k ≤ n := le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) k) hn
  let I := Fin n × Fin n
  let P := fun p : I → Bool => ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ i j, i ≠ j → p (f i, f j) = true
  let Q := fun p : I → Bool => ∃ col : Fin n → Fin (k-1),
    ∀ u v, u ≠ v → p (u,v) = true → col u ≠ col v
  let T := fun (p : I → Bool) (x : I) =>
    if x.1 = x.2 then false else p (min x.1 x.2, max x.1 x.2)
  have symmT (p : I → Bool) (u v : Fin n) :
      T p (u,v) = T p (v,u) ∧ T p (u,u) = false := by
    simp [T, min_comm u v, max_comm u v, eq_comm (a := u) (b := v)]
  have pos : ∃ p, P p := ⟨fun _ => true, Fin.castLE hkn, Fin.castLE_injective hkn, by intros; rfl⟩
  have neg : ∃ q, Q q := ⟨fun _ => false, fun _ => ⟨0, by omega⟩, by simp⟩
  let V := fun g p => val g (T p)
  have transport (p q : I → Bool) (hp : P p) (hq : Q q) : V out q < V out p := by
    apply sep _ _ (symmT p) (symmT q)
    · obtain ⟨f,hf,h⟩ := hp
      refine ⟨f,hf,?_⟩
      intro i j hij
      have ne := hf.ne hij
      change (if f i = f j then false else p (min (f i) (f j),max (f i) (f j))) = true
      rw [ite_eq_right ne]
      rcases le_total (f i) (f j) with hl|hl
      · rw [min_eq_left hl,max_eq_right hl]; exact h i j hij
      · rw [min_eq_right hl,max_eq_left hl]; exact h j i hij.symm
    · obtain ⟨c,h⟩ := hq
      refine ⟨c,?_⟩
      intro u v huv
      simp only [T, ite_eq_right huv]
      rcases le_total u v with hl|hl
      · rw [min_eq_left hl,max_eq_right hl]; exact h u v huv
      · rw [min_eq_right hl,max_eq_left hl]; exact fun he => (h v u huv.symm he).symm
  obtain ⟨m,W,o,hm,hg,hu,hl⟩ := OG.Sb3262ca00162d65a7cf8bf072ef1b4a4
    α I S a0 a1 P Q V out ha pos neg (by
      intro g
      rcases gates g with ⟨v,h⟩|⟨c,h⟩|⟨i,j,op,hi,hj,mono,h⟩
      · by_cases he : v.1 = v.2
        · exact Or.inr (Or.inl ⟨a0, fun p => by simp [V,h,T,he]⟩)
        · exact Or.inl ⟨(min v.1 v.2,max v.1 v.2), fun p => by simp [V,h,T,he]⟩
      · exact Or.inr (Or.inl ⟨c, fun p => h (T p)⟩)
      · exact Or.inr (Or.inr ⟨i,j,op,hi,hj,mono,fun p => h (T p)⟩)) transport
  exact le_trans (floor k n m W o (by omega) hn hg hu hl) hm
