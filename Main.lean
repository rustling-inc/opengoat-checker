import Mathlib

theorem OG.S45460018191532d27171a8da27877220 : let V := fun n : ℕ => Fin n → ℤ;
let M := fun n : ℕ => Fin n → Fin n → ℤ;
let L := Option (Fin 3) × Bool;
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0);
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x;
let cross := fun (x y : V 2) => x 0 * y 1 - x 1 * y 0;
let act := fun (U : M 2) (z : V 2) (i : Fin 2) => ∑ j, U i j * z j;
let det := fun (D : M 2) => D 0 0 * D 1 1 - D 0 1 * D 1 0;
let U := L → M 2;
let R := L → M 4;
let S := Fin 3 → Fin 2 → Fin 4 → ℤ;
let leftOk := fun (A : U) (x : V 2) =>
  fit 2 A ![1,1,1] ![1,0,0] ∧ A (none,true) ≠ A (none,false) ∧
  A (none,false) ≠ 0 ∧ act (A (none,false)) x = 0 ∧
  act (A (none,true)) x ≠ 0 ∧ det (A (none,false)) = 0 ∧
  det (A (none,true)) ≠ 0 ∧ cross x (act (A (none,true)) x) = 0;
let works := fun (A : U) (B : R) (x : V 2) (y : V 4) (C : S) =>
  leftOk A x ∧ fit 4 B ![1,1,1] ![0,1,0] ∧ B (none,true) ≠ B (none,false) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c);
let along := fun (A : U) (x : V 2) (c : Fin 3) =>
  cross x (act (A (some c,false)) x) = 0;
let tr := fun (N : M 2) => N 0 0 + N 1 1;

∀ (A : U) (B : R) (x : V 2) (y : V 4) (C : S), works A B x y C →
  (∀ c, along A x c) → ∀ w : List L, (∀ e ∈ w, e.1 ≠ none) →
    run 2 A x w ≠ 0 ∧ cross x (run 2 A x w) = 0 := by
  intro V M L fit run cross act det U R S leftOk works along tr A B x y C hw ha
  have nx : x ≠ 0 := by
    intro eq
    exact hw.1.2.2.2.2.1 (by rw [eq]; funext i; change (∑ j, A (none,true) i j * (0:ℤ)) = 0; simp)
  have nz (c : Fin 3) (b : Bool) : act (A (some c,b)) x ≠ 0 := by
    intro eq
    have h := (hw.2.2.2 [(some c,b)] (by simp) (by simp) c).mpr (by simp)
    apply h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hi : run 2 A x [(some c,b)] i = 0 := congrFun eq i
    rw [hi,mul_zero,zero_mul]
  have span (c : Fin 3) (b : Bool) : cross x (act (A (some c,b)) x) = 0 := by
    cases b
    · exact ha c
    obtain ⟨u,v,h0,hf⟩ := hw.1.1
    obtain ⟨a,d,h,he⟩ := hf c
    let N := A (none,false)
    have z : act N x = 0 := hw.1.2.2.2.1
    have hN (i) : N i 0 * x 0 + N i 1 * x 1 = 0 := by simpa [act,Fin.sum_univ_two] using congrFun z i
    have hu (i) : act (A (none,true)) x i = u i * (v 0*x 0 + v 1*x 1) := by
      simp only [act,Fin.sum_univ_two,h0]
      unfold N at hN
      linear_combination hN i
    have hd (i) : act (A (some c,false)) x i = a 0 i * (d 0 0*x 0 + d 0 1*x 1) := by
      simp [act,Fin.sum_univ_two,(he i 0).1,(he i 1).1,show (![1,1,1] : Fin 3 → ℕ) c = 1 by fin_cases c <;> rfl]
      unfold N at hN
      linear_combination hN i
    have ax (w : V 2) (t : ℤ) (m : V 2) (hm : m ≠ 0) (hc : cross x m = 0)
        (eq : ∀ i, m i = w i * t) : cross x w = 0 := by
      have ht : t ≠ 0 := by
        intro h; apply hm; funext i; change m i = 0; simp [eq,h]
      apply (mul_eq_zero.mp (show cross x w * t = 0 by
        unfold cross at *
        rw [eq,eq] at hc
        linear_combination hc)).resolve_right ht
    have ux := ax u _ _ hw.1.2.2.2.2.1 hw.1.2.2.2.2.2.2.2 hu
    have aa := ax (a 0) _ _ (nz c false) (ha c) hd
    unfold cross at ux aa ⊢
    have hF := ha c
    unfold along cross act at hF
    simp only [Fin.sum_univ_two] at hF
    simp only [act,Fin.sum_univ_two,(he _ _).2]
    have r : (![1,1,1] : Fin 3 → ℕ) c = 1 := by fin_cases c <;> rfl
    simp [r]
    split_ifs <;> grind
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨nx,by simp [run,cross,mul_comm]⟩
  | append_singleton w e ih =>
    intro h
    obtain ⟨hn,hc⟩ := ih (fun d hd => h d (List.mem_append_left _ hd))
    obtain ⟨o,b⟩ := e
    cases o with
    | none => exact False.elim (h (none,b) (by simp) rfl)
    | some c =>
      let z := run 2 A x w
      let D := A (some c,b)
      have hd : act D x ≠ 0 := nz c b
      have hs : cross x (act D x) = 0 := span c b
      have hzc : x 0 * z 1 - x 1 * z 0 = 0 := hc
      have ex : ∃ i, z i ≠ 0 := by by_contra! h'; exact hn (funext h')
      obtain ⟨i,hi⟩ := ex
      have xz (j) : x j * z i = x i * z j := by
        fin_cases i <;> fin_cases j <;> simp <;> linarith
      have xi : x i ≠ 0 := by
        intro hx
        apply nx
        funext j
        exact (mul_eq_zero.mp (by rw [xz,hx,zero_mul] : x j * z i = 0)).resolve_right hi
      have prop (j) : act D x j * z i = act D z j * x i := by
        simp only [act,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_assoc,xz]; ring
      have ew : run 2 A x (w ++ [(some c,b)]) = act D z := by unfold run; rw [List.foldl_append]; rfl
      rw [ew]
      constructor
      · intro hz
        apply hd
        funext j
        exact (mul_eq_zero.mp (by rw [prop,hz]; simp : act D x j * z i = 0)).resolve_right hi
      · apply (mul_eq_zero.mp (show cross x (act D z) * x i = 0 by
          unfold cross at hs ⊢
          rw [sub_mul,mul_assoc,← prop,mul_assoc,← prop]
          linear_combination z i * hs)).resolve_right xi
