import Mathlib

theorem OG.S6babbb85f52d4b6fa298b1f5159a5274 : let I := Fin 3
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
∀ (s : Str) (r : Ratios), nonzero r → law s r →
  ∀ (u v : W) (a b c : J), caps (tri u v a b c) →
    agrees s (tri u v a b c) (tri u v a red c) := by
  intro I L W J red skip kept legal good Str hit caps goal phase Ratios nonzero tri block edge bridge law agrees loose cost compact normal reduction s r nz hl u v a b c hc i
  have rule (x y : W) (p q t w : J) (h : caps (block x y p q t w)) :
      s i (block x y p q t w) = 0 ↔ s i (edge x y p w) = 0 := by
    have e := hl x y p q t w h i
    have he : (s i (block x y p q t w) : ℚ) = 0 ↔ (s i (edge x y p w) : ℚ) = 0 := by
      rw [e,mul_eq_zero,or_iff_right (nz _ _ _ _ _ _)]
    exact_mod_cast he
  have cap : caps (bridge u v a b c) := by
    cases a <;> cases b <;> simpa [caps,legal,kept,bridge,tri,skip,red,J,W,L,List.filter_append] using hc
  have l : block (u ++ [skip a]) v b red red c = bridge u v a b c := by simp [block,bridge,W,L,List.append_assoc]
  have h : block u (skip c :: v) a b red red = bridge u v a b c := by simp [block,bridge,W,L,List.append_assoc]
  have one := rule (u ++ [skip a]) v b red red c (l.symm ▸ cap)
  have two := rule u (skip c :: v) a b red red (h.symm ▸ cap)
  rw [l] at one
  rw [h] at two
  simpa [tri,edge,W,L,List.append_assoc] using one.symm.trans two
