import Mathlib

theorem OG.Sa2e922d6e2e0b6ce4bd9175fbb9ac686 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let run := fun (A : L → M) (x : V) (w : List L) ↦ w.foldl (fun t e i ↦ ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) ↦ ∑ i, P c k i * u i
∀ (A : L → M) (x : V) (w z : List L) (e f : L), A e = A f → run A x (w ++ e :: z) = run A x (w ++ f :: z) := by
  intro I V M L run out A x w z e f h
  simp only [run,List.foldl_append,List.foldl_cons,h]
