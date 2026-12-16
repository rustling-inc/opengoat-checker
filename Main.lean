import Mathlib

theorem OG.S3d9e3e521248fa45960ede84ced2c0fd : let I := Fin 3;
let L := Option I × Bool;
let V := fun n : ℕ => Fin n → ℚ;
let E := fun n : ℕ => Module.End ℚ (V n);
let R := Bool → L → E 3;
let sk := fun i : I => ((some i,true) : L);
let D := fun (A : R) (a b : I) => (A true (sk b)).comp (A false (sk a));
let mid := fun (A : R) (e : L) => (A true (sk 0)).comp (A false e);
let stable := fun (A : R) (n : ℕ) (a b : I) =>
  Module.finrank ℚ (LinearMap.range (D A a b)) = n ∧
  ∀ c : I, Module.finrank ℚ (LinearMap.range ((D A a b).comp ((mid A (sk c)).comp (D A a b)))) = n;
let factor := fun (n : ℕ) (T : E 3) (U : V n →ₗ[ℚ] V 3) (P : V 3 →ₗ[ℚ] V n) =>
  T = U.comp P ∧ Function.Injective U ∧ Function.Surjective P;
let shrink := fun (n : ℕ) (A : R) (U : V n →ₗ[ℚ] V 3) (P : V 3 →ₗ[ℚ] V n) (e : L) =>
  P.comp ((mid A e).comp U);
let expanded := fun (a b : I) (w : List L) => [sk a,sk b] ++ w.flatMap (fun e => [e,sk 0,sk a,sk b]);
let run := fun (A : R) (x : V 3) (w : List L) =>
  w.foldl (fun (z : Bool × V 3) e => (!z.1, A z.1 e z.2)) (false,x);
let fixed := fun (n : ℕ) (T : L → E n) (x : V n) (w : List L) =>
  w.foldl (fun z e => T e z) x;
let fit := fun (n : ℕ) (T : L → E n) (r p : I → ℕ) =>
  ∃ (u : V n) (v : V n →ₗ[ℚ] ℚ),
    (∀ x, T (none,true) x = T (none,false) x + (v x) • u) ∧
    ∀ c : I, ∃ (a : Fin 2 → V n) (b : Fin 2 → V n →ₗ[ℚ] ℚ) (h : Fin 2 → ℚ), ∀ x : V n,
      T (some c,false) x = T (none,false) x + (∑ k : Fin 2, if k.val < r c then (b k x) • a k else 0) ∧
      T (some c,true) x = T (some c,false) x +
        (v x + ∑ k : Fin 2, if k.val < p c then h k * b k x else 0) •
        (u + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k • a k else 0);
let inv := fun (n : ℕ) (T : L → E n) => ∀ c : I, Function.Bijective (T (sk c));
let observe := fun (m n : ℕ) => V m →ₗ[ℚ] V n →ₗ[ℚ] ℚ;
let allowed := fun (w : List L) => (w.filter fun e => !e.2).length ≤ 2 ∧ (w.filter fun e => e.1.isNone).length ≤ 1;
let clean := fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c;

∀ T H : E 3,
  Module.finrank ℚ (LinearMap.range (T.comp (H.comp T))) = Module.finrank ℚ (LinearMap.range T) →
  LinearMap.range (T.comp (H.comp T)) = LinearMap.range T := by
  intro I L V E R sk D mid stable factor shrink expanded run fixed fit inv observe allowed clean T H h
  apply Submodule.eq_of_le_of_finrank_eq _ h
  exact LinearMap.range_comp_le_range _ _
