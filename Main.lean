import Mathlib

theorem OG.S5476a2ba485897fa18ed9b65302b55cf : let I := Fin 3
let L := Option I × Bool
let W := List L
let J := Option I
let red : J := some 0
let skip := fun a : J => ((a,true) : L)
let kept := fun (w : W) => w.filter fun e => !e.2
let legal := fun (w : W) => (w.filter fun e => e.1.isNone).length ≤ 1
let good := fun (i : I) (w : W) => ∀ e ∈ w, e.2 = true ∨ e.1 = some i
let Str := I → W → ℤ
let hit := fun (s : Str) (w : W) => ∀ i, s i w ≠ 0 ↔ good i w
let caps := fun w : W => legal w ∧ (kept w).length ≤ 2
let goal := fun w : W => legal w ∧ (w.length ≤ 3 ∨ (kept w).length ≤ 2)
let phase := fun (u : W) => decide (u.length % 2 = 1)
let Ratios := I → J → J → J → J → Bool → ℚ
let nonzero := fun r : Ratios => ∀ i a b c d p, r i a b c d p ≠ 0
let tri := fun (u v : W) (a b c : J) => u ++ [skip a,skip b,skip c] ++ v
let block := fun (u v : W) (a b c d : J) => u ++ [skip a,skip b,skip c,skip d] ++ v
let edge := fun (u v : W) (a d : J) => u ++ [skip a,skip d] ++ v
let bridge := fun (u v : W) (a b c : J) => u ++ [skip a,skip b,skip red,skip red,skip c] ++ v
let law := fun (s : Str) (r : Ratios) =>
  ∀ (u v : W) (a b c d : J), caps (block u v a b c d) → ∀ i,
    (s i (block u v a b c d) : ℚ) = r i a b c d (phase u) * (s i (edge u v a d) : ℚ)
let agrees := fun (s : Str) (w z : W) => ∀ i, s i w = 0 ↔ s i z = 0
let loose := fun (w : W) => (w.filter fun e => e.2 && decide (e.1 ≠ red)).length
let cost := fun w : W => w.length + loose w
let compact := fun w : W => ¬ ∃ u v a b c d, w = block u v a b c d
let normal := fun w : W => compact w ∧ ∀ u v a b c, w = tri u v a b c → b = red
let reduction := fun (s : Str) (w z : W) =>
  legal z ∧ kept z = kept w ∧ z.length ≤ w.length ∧ phase z = phase w ∧ agrees s w z
∀ w : W, goal w → ¬ caps w → normal w ∧ w.length = 3 ∧ kept w = w := by
  intro I L W J red skip kept legal good Str hit caps goal phase Ratios nonzero tri block edge bridge law agrees loose cost compact normal reduction w hw hn
  have hk : ¬ (kept w).length ≤ 2 := fun h => hn ⟨hw.1,h⟩
  have hl := hw.2.resolve_right hk
  have hle : (kept w).length ≤ w.length := List.length_filter_le _ _
  have eq : kept w = w := by
    apply List.Sublist.eq_of_length (List.filter_sublist)
    change (kept w).length = w.length
    omega
  refine ⟨⟨?_,?_⟩,by omega,eq⟩
  · rintro ⟨u,v,a,b,c,d,rfl⟩
    simp [block,W,L] at hl
    <;> omega
  · rintro u v a b c rfl
    have mem : skip b ∈ kept (tri u v a b c) := by rw [eq]; simp [tri,W,L]
    simp [kept,skip,W,L] at mem
