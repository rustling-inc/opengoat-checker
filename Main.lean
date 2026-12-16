import Mathlib

theorem OG.S9fd915ed2d6ab17e1c9ed6ae74427160 : let C := Fin 4
let V := Fin 5 → ℤ
let e : V := fun i ↦ if i = 0 then 1 else 0
let f : C → C := ![0,1,0,0]
let g : C → C := ![0,0,2,3]
let h : C → C := ![0,0,2,0]
let j : C → C := ![0,1,0,3]
let dot := fun (p x : V) ↦ ∑ i : Fin 5, p i * x i
let scan := fun (a b : C → C) (v : C → V) (w : List C) ↦
  w.foldl (fun x l i ↦ x i - (if i = Fin.succ (b l) then dot (v (a l)) x else 0)) e
∀ (u v : C → V) (B : Fin 5 → V) (P Q R S : Fin 3 → V),
  (∀ w : List C, w.count 0 ≤ 1 → w.length ≤ 3 → ∀ t : Fin 3,
    let x := scan f g u w
    let y := scan h j v w.reverse
    let common := ∑ i : Fin 5, x i * dot (B i) y
    (common + dot (P t) x * dot (Q t) y + dot (R t) x * dot (S t) y ≠ 0 ↔ ∀ l ∈ w, l = t.succ)) →
  let M := fun (w : List C) (i k : Fin 5) ↦ scan f g u w i * scan h j v w.reverse k
  ∀ t : Fin 3, ∀ a b : ℤ, ¬ ∀ i j, M [t.succ,t.succ,t.succ] i j = a * M [0,t.succ,t.succ] i j + b * M [t.succ,t.succ,0] i j := by
  intro C V e f g h j dot scan u v B P Q R S pass M t a b eq
  let X := [t.succ,t.succ,t.succ]
  let Y := [(0:C),t.succ,t.succ]
  let Z := [t.succ,t.succ,(0:C)]
  let F := fun (D : Fin 5 → V) (w : List C) => ∑ i, ∑ k, D i k * M w i k
  have lin (D) : F D X = a * F D Y + b * F D Z := by
    unfold F
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    unfold X Y Z
    rw [eq]
    ring
  let mul := fun (p q : V) i k => p i * q k
  let val := fun w => F B w + F (mul (P t) (Q t)) w + F (mul (R t) (S t)) w
  have pure (p q : V) (w) : F (mul p q) w = dot p (scan f g u w) * dot q (scan h j v w.reverse) := by
    unfold F dot
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold mul M
    ring
  have test (w : List C) (cnt : w.count 0 ≤ 1) (len : w.length ≤ 3) : val w ≠ 0 ↔ ∀ l ∈ w, l = t.succ := by
    have common : F B w = ∑ i, scan f g u w i * dot (B i) (scan h j v w.reverse) := by
      unfold F dot
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold M
      ring
    unfold val
    rw [common,pure,pure]
    exact pass w cnt len t
  have ne : (0:C) ≠ t.succ := (Fin.succ_ne_zero t).symm
  have tx : val X ≠ 0 := (test X (by simp [X,Y,Z,C,List.count_cons,Fin.succ_ne_zero,ne]) le_rfl).mpr (by simp [X])
  have ty : val Y = 0 := not_ne_iff.mp fun hn => ne ((test Y (by simp [X,Y,Z,C,List.count_cons,Fin.succ_ne_zero,ne]) le_rfl).mp hn _ (by simp [Y]))
  have tz : val Z = 0 := not_ne_iff.mp fun hn => ne ((test Z (by simp [X,Y,Z,C,List.count_cons,Fin.succ_ne_zero,ne]) le_rfl).mp hn _ (by simp [Z]))
  apply tx
  have l : val X = a * val Y + b * val Z := by
    unfold val
    rw [lin,lin,lin]
    ring
  rw [l,ty,tz];ring
