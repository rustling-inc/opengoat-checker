import Mathlib

theorem OG.S21a122489f68f28c04631330a2e22515 : let I := Fin 3;
let V := I → ℤ;
let M := Matrix I I ℤ;
let L := Option I × Bool;
let fit := fun (A : L → M) (p s : I → Bool) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
    ∃ (a b : V) (h : ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + a i * b j ∧
      A (some c,true) i j = A (some c,false) i j +
        (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j);
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x;
let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i;
let R := L → M;
let S := I → Fin 2 → V;
let blind := fun (B : R) (z : V) => (B (none,true)).mulVec z = (B (none,false)).mulVec z;
let quiet := fun (B : R) (y : V) (n : ℕ) =>
  ∀ w : List L, w.length ≤ n → (∀ e ∈ w, e.1 ≠ none) → blind B (run B y w.reverse);
let both := fun (A B : R) =>
  fit A ![true,true,false] ![true,false,false] ∧ fit B ![false,false,true] ![false,true,true] ∧
  B (none,true) ≠ B (none,false);
let passes := fun (A B : R) (x y : V) (P Q : S) (w : List L) =>
  ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0);
let solves := fun (A B : R) (x y : V) (P Q : S) =>
  both A B ∧ ∀ w : List L, w.length ≤ 3 → (w.filter fun e => e.1.isNone).length ≤ 1 → passes A B x y P Q w;
let two : Bool → Bool → List L := fun d e => [(some 0,d),(some 1,e)];
let fixed := fun (B : R) (y : V) => ∀ d e : Bool,
  run B y (two d e).reverse = run B y (two false false).reverse;
let col := fun (A : R) => ∃ (u : V) (g : V → ℤ), ∀ z : V,
  (A (some 1,true)).mulVec z = (A (some 1,false)).mulVec z + (g z) • u;
let four := fun (A B : R) (x y : V) (P Q : S) =>
  ∀ d e : Bool, passes A B x y P Q (two d e);
∀ (A B : R) (x y : V) (P Q : S), fixed B y → four A B x y P Q →
  ∀ (u : V) (g : V → ℤ),
    (∀ z : V, (A (some 1,true)).mulVec z = (A (some 1,false)).mulVec z + (g z) • u) →
    ∑ k : Fin 2, out P 2 u k * out Q 2 (run B y (two false false).reverse) k = 0 := by
  intro I V M L fit run out R S blind quiet both passes solves two fixed col four A B x y P Q hf hp u g h
  let z := (A (some 0,false)).mulVec x
  let score := fun (c : I) (v : V) => ∑ k : Fin 2, out P c v k * out Q c (run B y (two false false).reverse) k
  have diff (c : I) : score c (run A x (two false true)) = score c (run A x (two false false)) + g z * score c u := by
    change score c ((A (some 1,true)).mulVec z) = score c ((A (some 1,false)).mulVec z) + _
    rw [h]
    have lin (v : V) (k : Fin 2) : out P c (v + g z • u) k = out P c v k + g z * out P c u k := by
      unfold out
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change P c k i * (v i + g z * u i) = _
      ring
    unfold score
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [lin]
    ring
  have a : score 0 (run A x (two false false)) = 0 := (hp false false 0).1 (by simp [two] <;> decide)
  have b := (hp false true 0).2 (by decide) (by simp [two])
  rw [hf false true] at b
  have nz : g z ≠ 0 := by
    intro hz
    exact b ((diff 0).trans (by rw [a,hz,zero_mul,zero_add]))
  have d := (hp false true 2).1 (by simp [two] <;> decide)
  rw [hf false true] at d
  have e : score 2 (run A x (two false false)) = 0 := (hp false false 2).1 (by simp [two] <;> decide)
  have eq := diff 2
  rw [e,zero_add] at eq
  exact (mul_eq_zero.mp (eq.symm.trans d)).resolve_left nz
