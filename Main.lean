import Mathlib

theorem OG.Sa5511b7b924f89b388d50d04d4f4368d : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x;
let valid := fun (w : List L) => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
let fits := fun (A B : L → M) =>
  fit A ![1,1,1] ![1,1,1] ∧ fit B ![1,1,1] ![1,1,0] ∧
  A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false)
let row := fun (A B : L → M) (x y : V) (w : List L) (i j : I) =>
  run A x w i * run B y w.reverse j
let clean := fun (c : I) (w : List L) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let val := fun (D R : M) => ∑ i : I, ∑ j : I, D i j * R i j
let separates := fun (S : List L → Prop) (T : List L → M) (c : I) (w : List L) =>
  ∃ D : M, val D (T w) ≠ 0 ∧ ∀ v : List L, S v → ¬ clean c v → val D (T v) = 0
let passes := fun (S : List L → Prop) (T : List L → M) (C : I → M) =>
  ∀ w : List L, S w → ∀ c : I, (val (C c) (T w) ≠ 0 ↔ clean c w)
∀ (T : List L → M) (S : List L → Prop), (∀ w, S w → valid w) →
  ((∃ C : I → M, passes S T C) ↔
    ∀ (c : I) (w : List L), S w → clean c w → separates S T c w) := by
  classical
  intro I V M L fit run valid fits row clean val separates passes T S hv
  constructor
  · rintro ⟨C,h⟩ c w hw hc
    exact ⟨C c,(h w hw c).mpr hc,fun v hs hn => Classical.byContradiction fun hne => hn ((h v hs c).mp hne)⟩
  intro h
  have fin (n : ℕ) : Set.Finite {w : List L | w.length ≤ n} := by
    induction n with
    | zero => simpa using (Set.finite_singleton ([] : List L))
    | succ n ih =>
      apply Set.Finite.subset (((Set.finite_univ (α := L)).prod ih).image
        (fun p : L × List L => p.1 :: p.2) |>.insert [])
      rintro (_|⟨a,w⟩) hw
      · exact Or.inl rfl
      · exact Or.inr ⟨(a,w),⟨Set.mem_univ _,Nat.le_of_succ_le_succ hw⟩,rfl⟩
  have get (c : I) : ∃ D : M, ∀ w, S w → (val D (T w) ≠ 0 ↔ clean c w) := by
    let W := {w : List L | S w ∧ clean c w}
    have fw : W.Finite := (fin 3).subset fun w hw => (hv w hw.1).2
    let zero := fun D : M => ∀ v, S v → ¬ clean c v → val D (T v) = 0
    have aux (U : Set (List L)) (hu : U.Finite) (sub : U ⊆ W) :
        ∃ D : M, zero D ∧ ∀ w ∈ U, val D (T w) ≠ 0 := by
      induction U, hu using Set.Finite.induction_on with
      | empty => exact ⟨fun _ _ => 0,by simp [zero,val],by simp⟩
      | @insert a U ha hu ih =>
        obtain ⟨D,hd,hd'⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) sub)
        obtain ⟨hs,hc⟩ := sub (Set.mem_insert a U)
        obtain ⟨E,he,hz⟩ := h c a hs hc
        let R := fun k : ℤ => fun i j : I => E i j + k * D i j
        have lin (k : ℤ) (w) : val (R k) (T w) = val E (T w) + k * val D (T w) := by
          simp [val,R,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
        let bad := fun w => {k : ℤ | val (R k) (T w) = 0}
        have small (w) (hw : w ∈ U) : (bad w).Finite := by
          apply Set.Subsingleton.finite
          intro k hk j hj
          change val (R k) (T w) = 0 at hk
          change val (R j) (T w) = 0 at hj
          rw [lin] at hk hj
          exact mul_right_cancel₀ (hd' w hw) (by linarith)
        have fa : (bad a).Finite := by
          by_cases hda : val D (T a) = 0
          · have eq : bad a = ∅ := by ext k; simp [bad,lin,hda,he]
            rw [eq]; exact Set.finite_empty
          · apply Set.Subsingleton.finite
            intro k hk j hj
            change val (R k) (T a) = 0 at hk
            change val (R j) (T a) = 0 at hj
            rw [lin] at hk hj
            exact mul_right_cancel₀ hda (by linarith)
        obtain ⟨k,hk⟩ := (fa.union (hu.biUnion small)).exists_notMem
        refine ⟨R k,fun v h1 h2 => ?_,?_⟩
        · rw [lin,hz v h1 h2,hd v h1 h2]; ring
        · intro w hw h0
          rcases hw with rfl|hw
          · exact hk (Or.inl h0)
          · exact hk (Or.inr (Set.mem_iUnion₂.mpr ⟨w,hw,h0⟩))
    obtain ⟨D,hd,hd'⟩ := aux W fw (Set.Subset.rfl)
    exact ⟨D, fun w hw => ⟨fun hne => Classical.byContradiction fun hn => hne (hd w hw hn),fun hc => hd' w ⟨hw,hc⟩⟩⟩
  choose C hC using get
  exact ⟨C,fun w hw c => hC c w hw⟩
