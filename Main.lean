import Mathlib
import PEqualNP.Defs.UniformTemplate

theorem OG.S216b53de1618eefae04d16789ae32f46 : open PEqualNP.UniformTemplate in
let B := ℕ → List Rule
let Pred := ℕ → ℕ → ℕ → Prop
let slot := fun (r a : ℕ) => 1 ≤ a ∧ a ≤ r
let shape := fun (r : ℕ) (g : B) (k : ℕ) =>
  0 < k ∧ (∀ j : ℕ, (g j).length = k) ∧ ∀ j d : ℕ, wfAux r d true j (g j) = true
let reads := fun (r : ℕ) (g : B) (k : ℕ) (P : Pred) =>
  ∀ (n m : ℕ) (T R : List Rule) (prv : List ℕ), 1 ≤ n →
  let j := T.length
  let Z := round n r m (T ++ g j ++ R) prv
  ∀ t < n^r, Nat.testBit (getRel Z (j+k)) t = true ↔ P n m t
let cert := fun (r : ℕ) (g : B) (k : ℕ) (P : Pred) => shape r g k ∧ reads r g k P
let negB := fun (g : B) (j : ℕ) => g j ++ [Rule.not (j+(g j).length)]
let exB := fun (a : ℕ) (g : B) (j : ℕ) => g j ++ [Rule.ex a (j+(g j).length)]
let joinB := fun (op : ℕ → ℕ → Rule) (g h : B) (j : ℕ) =>
  let i := j + (g j).length
  g j ++ h i ++ [op i (i+(h i).length)]
let andB := joinB Rule.and
let orB := joinB Rule.or
let ltB := fun (x y j : ℕ) => [Rule.lt x y]
let allB := fun (x : ℕ) (gs : List B) => gs.foldr andB (fun _ => [Rule.eq x x])
let anyB := fun (x : ℕ) (gs : List B) => gs.foldr orB (ltB x x)
let below := fun (x y : ℕ) => negB (ltB y x)
let inB := fun (a b x : ℕ) => negB (orB (ltB x a) (ltB b x))
let sameB := fun (a b x y w j : ℕ) =>
  [Rule.lt w a, Rule.lt b w, Rule.or (j+1) (j+2),
   Rule.E x w, Rule.E y w, Rule.not (j+4), Rule.not (j+5),
   Rule.and (j+4) (j+7), Rule.and (j+6) (j+5), Rule.or (j+8) (j+9),
   Rule.and (j+3) (j+10), Rule.ex w (j+11), Rule.not (j+12)]
let twins := fun (n m l h i j : ℕ) =>
  ∀ v < n, (v < l ∨ h < v) → adj m i v = adj m j v
let safe := fun (r a b x y w : ℕ) =>
  slot r a ∧ slot r b ∧ slot r x ∧ slot r y ∧ slot r w ∧
  w ≠ a ∧ w ≠ b ∧ w ≠ x ∧ w ≠ y
let ready := fun (r a b z w : ℕ) (xs : List ℕ) =>
  slot r a ∧ slot r b ∧ slot r z ∧ slot r w ∧
  z ≠ a ∧ z ≠ b ∧ w ≠ a ∧ w ≠ b ∧ w ≠ z ∧
  ∀ x ∈ xs, slot r x ∧ z ≠ x ∧ w ≠ x
let covers := fun (a b : ℕ) (xs : List ℕ) (n m t v : ℕ) =>
  ∃ x ∈ xs, dig n t x ≤ v ∧ twins n m (dig n t a) (dig n t b) (dig n t x) v
let total := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  ∀ v < n, dig n t a ≤ v → v ≤ dig n t b → covers a b xs n m t v
let sampleB := fun (a b z w x : ℕ) => andB (below x z) (sameB a b x z w)
let coverB := fun (a b z w : ℕ) (xs : List ℕ) =>
  anyB a (xs.map (sampleB a b z w))
let missB := fun (a b z w : ℕ) (xs : List ℕ) =>
  andB (inB a b z) (negB (coverB a b z w xs))
let totalB := fun (a b z w : ℕ) (xs : List ℕ) => negB (exB z (missB a b z w xs))
let inList := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  ∀ x ∈ xs, dig n t a ≤ dig n t x ∧ dig n t x ≤ dig n t b
let memberB := fun (a b : ℕ) (xs : List ℕ) => allB a (xs.map (inB a b))
let pairs := fun xs : List ℕ =>
  (xs.foldr (fun (x : ℕ) (s : List ℕ × List (ℕ × ℕ)) =>
    (x :: s.1, s.1.map (fun y => (x,y)) ++ s.2)) ([],[])).2
let apart := fun (a b n m t : ℕ) (x y : ℕ) =>
  dig n t x < dig n t y ∧ ¬ twins n m (dig n t a) (dig n t b) (dig n t x) (dig n t y)
let cmpB := fun (a b w : ℕ) (e : ℕ × ℕ) =>
  andB (ltB e.1 e.2) (negB (sameB a b e.1 e.2 w))
let sepB := fun (a b w : ℕ) (xs : List ℕ) => allB a ((pairs xs).map (cmpB a b w))
let goal := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  inList a b xs n m t ∧ xs.Pairwise (apart a b n m t) ∧ total a b xs n m t
let checkB := fun (a b z w : ℕ) (xs : List ℕ) =>
  andB (memberB a b xs) (andB (sepB a b w xs) (totalB a b z w xs))
let price := fun k : ℕ => 13 + 22*k + 17*(k*(k-1)/2)
∀ r a b z w xs, ready r a b z w xs →
  (∀ x ∈ xs, safe r a b x z w) ∧
  (∀ x ∈ xs, ∀ y ∈ xs, safe r a b x y w) := by
  intro B Pred slot shape reads cert negB exB joinB andB orB ltB allB anyB below inB sameB twins safe ready covers total sampleB coverB missB totalB inList memberB pairs apart cmpB sepB goal checkB price r a b z w xs h
  obtain ⟨ha,hb,hz,hw,_,_,wa,wb,wz,allx⟩ := h
  constructor
  · intro x hx
    exact ⟨ha,hb,(allx x hx).1,hz,hw,wa,wb,(allx x hx).2.2,wz⟩
  · intro x hx y hy
    exact ⟨ha,hb,(allx x hx).1,(allx y hy).1,hw,wa,wb,(allx x hx).2.2,(allx y hy).2.2⟩
