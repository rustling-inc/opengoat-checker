import Mathlib
import PEqualNP.Defs.UniformTemplate

theorem OG.S9fc21d9c168bfab485f6191ddbd3ca7c : open PEqualNP.UniformTemplate in
let B := ℕ → List Rule
let Pred := ℕ → ℕ → ℕ → Prop
let slot := fun (r a : ℕ) => 1 ≤ a ∧ a ≤ r
let twins := fun (n m l h i j : ℕ) =>
  ∀ v < n, (v < l ∨ h < v) → adj m i v = adj m j v
let covers := fun (a b : ℕ) (xs : List ℕ) (n m t v : ℕ) =>
  ∃ x ∈ xs, dig n t x ≤ v ∧ twins n m (dig n t a) (dig n t b) (dig n t x) v
let total := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  ∀ v < n, dig n t a ≤ v → v ≤ dig n t b → covers a b xs n m t v
let inList := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  ∀ x ∈ xs, dig n t a ≤ dig n t x ∧ dig n t x ≤ dig n t b
let apart := fun (a b n m t : ℕ) (x y : ℕ) =>
  dig n t x < dig n t y ∧ ¬ twins n m (dig n t a) (dig n t b) (dig n t x) (dig n t y)
let goal := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  inList a b xs n m t ∧ xs.Pairwise (apart a b n m t) ∧ total a b xs n m t
let least := fun (n m l h v : ℕ) =>
  v < n ∧ l ≤ v ∧ v ≤ h ∧ ∀ u < n, l ≤ u → u ≤ h → twins n m l h v u → v ≤ u
let values := fun (n t : ℕ) (xs : List ℕ) => xs.map (dig n t)
let ordered := fun (n t : ℕ) (xs : List ℕ) => (values n t xs).Pairwise (fun x y => x < y)
let exactList := fun (a b : ℕ) (xs : List ℕ) (n m t : ℕ) =>
  ordered n t xs ∧ ∀ v : ℕ, v ∈ values n t xs ↔ least n m (dig n t a) (dig n t b) v
∀ (n m t a b : ℕ) (xs : List ℕ), 1 ≤ n → goal a b xs n m t → exactList a b xs n m t := by
  intro B Pred slot twins covers total inList apart goal least values ordered exactList n m t a b xs hn hg
  obtain ⟨inside,sep,allv⟩ := hg
  have bound (x) : PEqualNP.UniformTemplate.dig n t x < n := by
    unfold PEqualNP.UniformTemplate.dig
    first | exact Nat.mod_lt _ hn | (split_ifs <;> first | exact Nat.mod_lt _ hn | omega)
  have diff (x) (hx : x ∈ xs) (y) (hy : y ∈ xs)
      (he : twins n m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) (PEqualNP.UniformTemplate.dig n t x) (PEqualNP.UniformTemplate.dig n t y)) : x = y := by
    by_contra ne
    have pair : xs.Pairwise (fun i j => ¬ twins n m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) (PEqualNP.UniformTemplate.dig n t i) (PEqualNP.UniformTemplate.dig n t j)) :=
      sep.imp (fun h => h.2)
    have sym : ∀ {i j}, (¬ twins n m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) (PEqualNP.UniformTemplate.dig n t i) (PEqualNP.UniformTemplate.dig n t j)) → ¬ twins n m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) (PEqualNP.UniformTemplate.dig n t j) (PEqualNP.UniformTemplate.dig n t i) :=
      fun h q => h (fun u hu ho => (q u hu ho).symm)
    letI : Std.Symm (fun i j => ¬ twins n m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b) (PEqualNP.UniformTemplate.dig n t i) (PEqualNP.UniformTemplate.dig n t j)) := ⟨fun _ _ => sym⟩
    exact pair.forall hx hy ne he
  constructor
  · exact List.pairwise_map.mpr (sep.imp fun h => h.1)
  intro v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    refine ⟨bound _,(inside x hx).1,(inside x hx).2,?_⟩
    intro u hu l r h
    obtain ⟨y,hy,le,hyu⟩ := allv u hu l r
    have e := diff x hx y hy (fun i hi ho => (h i hi ho).trans (hyu i hi ho).symm)
    exact e.symm ▸ le
  · rintro ⟨hv,l,r,h⟩
    obtain ⟨x,hx,le,e⟩ := allv v hv l r
    have g := h _ (bound x) (inside x hx).1 (inside x hx).2 (fun i hi ho => (e i hi ho).symm)
    exact List.mem_map.mpr ⟨x,hx,le.antisymm g⟩
