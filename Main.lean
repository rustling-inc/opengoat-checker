import Mathlib

theorem OG.S00f531f7658856b2ac8078f59aa32bd6 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
let heads := fun p : List (Finset ℕ × Option ℕ) => (p.filterMap Prod.snd).toFinset
let valid := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : (Finset ℕ × Option ℕ)) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → c ∈ F ∧ c.1 ⊆ heads p
let model := fun (G : Finset (Finset ℕ × Option ℕ)) (Y : Finset ℕ) => ∀ c ∈ G, c.1 ⊆ Y → ∃ v ∈ Y, c.2 = some v
let cert := fun t : List (Finset ℕ × Option ℕ) => valid t ∧ (t.map Prod.snd).Nodup ∧ ∃ (p : List (Finset ℕ × Option ℕ)) (d : (Finset ℕ × Option ℕ)), t = p ++ [d] ∧ d.2 = none
let used := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : Finset ℕ × Option ℕ) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → ∀ v : ℕ, c.2 = some v → ∃ d ∈ q, v ∈ d.1
let edge := fun (c d : (Finset ℕ × Option ℕ)) => c ∈ F ∧ d ∈ F ∧ ∃ v ∈ d.1, c.2 = some v
let reach := Relation.ReflTransGen edge
let burn := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => p.foldl (fun (s : Finset (Finset ℕ × Option ℕ)) c => if c = e ∨ ∃ b ∈ s, ∃ v ∈ c.1, b.2 = some v then insert c s else s) ∅
let live := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => heads p \ ((burn e p).toList.filterMap Prod.snd).toFinset
let lost := fun (D : (Finset (Finset ℕ × Option ℕ))) (t : (List (Finset ℕ × Option ℕ))) => D.biUnion (fun e => burn e t)
let keep := fun (D : (Finset (Finset ℕ × Option ℕ))) (t : (List (Finset ℕ × Option ℕ))) => heads t \ ((lost D t).toList.filterMap Prod.snd).toFinset
∀ (t : (List (Finset ℕ × Option ℕ))), cert t → t.toFinset = F → used t → ∀ D : (Finset (Finset ℕ × Option ℕ)), D ⊆ F → ∀ v : ℕ, (v ∈ keep D t ↔ v ∈ heads t ∧ ∀ e ∈ D, v ∈ live e t) := by
  intro F heads valid model cert used edge reach burn live lost keep t _ _ _ D _ v
  simp only [keep, live, lost, Finset.mem_sdiff, List.mem_toFinset, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_biUnion]
  grind
