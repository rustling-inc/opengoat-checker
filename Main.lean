import Mathlib

theorem OG.S71dca63f6191585676d9aa6021214352 : let D := Fin 3 × Fin 3;
let Z := D → ℤ;
let Mat := D → Z;
let dot := fun (x y : Z) => ∑ i : D, x i * y i;
let times := fun (a : ℤ) (x : Z) (i : D) => a * x i;
let act := fun (Q : Mat) (x : Z) (i : D) => dot (Q i) x;
let oneQ : Mat := fun i j => if i = j then 1 else 0;
let tr := fun (Q : Mat) => ∑ i, Q i i;
let adj := fun (Q : Mat) => ∀ x y : Z, dot (act Q x) y = dot x (act Q y);
let scaled := fun (Q : Mat) (d : ℤ) => ∀ x : Z, act Q (act Q x) = times d (act Q x);
let pivot := fun (Q : Mat) (r : Z) => dot r (act Q r);
let raw := fun (Q : Mat) (r : Z) (i j : D) => pivot Q r * Q i j - act Q r i * act Q r j;
let St := Mat × ℤ × ℕ;
let start : St := (oneQ, 1, 0);
let advance := fun (s : St) (r : Z) =>
  if ∀ i : D, act s.1 r i = 0 then s
  else (raw s.1 r, s.2.1 * pivot s.1 r, s.2.2 + 1);
let build := fun (R : List Z) => R.foldl advance start;
let kills := fun (R : List Z) (v : Z) => ∀ r ∈ R, dot v r = 0;
let right := fun (s : St) (R : List Z) =>
  0 < s.2.1 ∧ adj s.1 ∧ scaled s.1 s.2.1 ∧
  (∀ x : Z, kills R (act s.1 x)) ∧ (∀ v : Z, kills R v → act s.1 v = times s.2.1 v);
let balance := fun (s : St) => tr s.1 + (s.2.2 : ℤ) * s.2.1 = 9 * s.2.1;
let box := fun (H : ℤ) (v : Z) => ∀ i, |v i| ≤ H;
let bound := fun (b : ℤ) (Q : Mat) => ∀ i, box b (Q i);
let grow := fun (H b : ℤ) => b + 162 * (H*b)^2;
let cap := fun (H : ℤ) (n : ℕ) => (grow H)^[n] (1 : ℤ);
let small := fun (H : ℤ) (R : List Z) => ∀ r ∈ R, box H r;
let feasible := fun (R : List Z) (K : Finset Z) =>
  ∃ v : Z, kills R v ∧ ∀ k ∈ K, dot v k ≠ 0;
let survives := fun (R : List Z) (K : Finset Z) => ∀ k ∈ K, act (build R).1 k ≠ 0;
let combine := fun (Q : Mat) (a : D → ℕ) (i : D) => ∑ j : D, (a j : ℤ) * Q j i;
let basisAt := fun (j i : D) => if i = j then (1 : ℤ) else 0;
let I := Fin 3;
let V := I → ℤ;
let M := I → I → ℤ;
let L := Option I × Bool;
let W := List L;
let letters := (Finset.univ : Finset L).toList;
let col := letters.filter fun e => e.1.isSome;
let holes := letters.filter fun e => e.1.isNone;
let blanks := fun (w : W) => (w.filter fun e => e.1.isNone).length;
let pairs := letters.flatMap fun a => letters.map fun b => [a,b];
let short := ((([[]] : List W)) ++ (letters.map fun a => [a]) ++ pairs).filter fun w => decide (blanks w ≤ 1);
let triples := fun (P Q R : List L) => P.flatMap fun a => Q.flatMap fun b => R.map fun c => [a,b,c];
let mid := triples col holes col;
let ends := triples holes col col ++ triples col col holes;
let both := short ++ mid ++ ends;
let need := fun (w : W) => blanks w ≤ 1 ∧ w.length ≤ 3 ∧ (w.length ≤ 2 ∨ blanks w = 1);
let good := fun (c : I) (w : W) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c;
let flag := fun (c : I) (w : W) => w.all (fun e => e.2 || (e.1 == some c));
let run := fun (A : L → M) (x : V) (w : W) => w.foldl (fun t e i => ∑ j, A e i j * t j) x;
let prod := fun (A B : L → M) (x y : V) (w : W) (p : D) => run A x w p.1 * run B y w.reverse p.2;
let rejected := fun (z : W → Z) (c : I) (ws : List W) => (ws.filter (fun w => !(flag c w))).map z;
let accepted := fun (z : W → Z) (c : I) (ws : List W) => ((ws.filter (flag c)).map z).toFinset;
let test := fun (z : W → Z) (c : I) (ws : List W) => survives (rejected z c ws) (accepted z c ws);
let predicts := fun (A B : L → M) (x y : V) (C : M) (c : I) (w : W) =>
  ((∑ i : I, ∑ j : I, C i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ good c w);

∀ w : W, w ∈ short ↔ blanks w ≤ 1 ∧ w.length ≤ 2 := by
  intro D Z Mat dot times act oneQ tr adj scaled pivot raw St start advance build kills right balance box bound grow cap small feasible survives combine basisAt I V M L W letters col holes blanks pairs short triples mid ends both need good flag run prod rejected accepted test predicts
  intro w
  have allmem (e : L) : e ∈ letters := by simp [letters]
  simp only [short, List.mem_filter, decide_eq_true_eq]
  rw [and_comm]
  apply and_congr_right
  intro _
  simp only [List.mem_append, List.mem_singleton, pairs, List.mem_flatMap, List.mem_map, allmem, true_and]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩ <;> simp 
  constructor
  · intro x h
    cases h
  · intro x y h
    cases h
