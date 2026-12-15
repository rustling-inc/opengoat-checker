import Mathlib

theorem OG.Sceb270366521ad9d9b8d05fe32bc3f42 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
let heads := fun p : List (Finset ℕ × Option ℕ) => (p.filterMap Prod.snd).toFinset
let valid := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : (Finset ℕ × Option ℕ)) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → c ∈ F ∧ c.1 ⊆ heads p
let model := fun (G : Finset (Finset ℕ × Option ℕ)) (Y : Finset ℕ) => ∀ c ∈ G, c.1 ⊆ Y → ∃ v ∈ Y, c.2 = some v
let cert := fun t : List (Finset ℕ × Option ℕ) => valid t ∧ (t.map Prod.snd).Nodup ∧ ∃ (p : List (Finset ℕ × Option ℕ)) (d : (Finset ℕ × Option ℕ)), t = p ++ [d] ∧ d.2 = none
let used := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : Finset ℕ × Option ℕ) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → ∀ v : ℕ, c.2 = some v → ∃ d ∈ q, v ∈ d.1
let edge := fun (c d : (Finset ℕ × Option ℕ)) => c ∈ F ∧ d ∈ F ∧ ∃ v ∈ d.1, c.2 = some v
let reach := Relation.ReflTransGen edge
let burn := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => p.foldl (fun (s : Finset (Finset ℕ × Option ℕ)) c => if c = e ∨ ∃ b ∈ s, ∃ v ∈ c.1, b.2 = some v then insert c s else s) ∅
let live := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => heads p \ ((burn e p).toList.filterMap Prod.snd).toFinset
∀ (t : List (Finset ℕ × Option ℕ)), cert t → t.toFinset = F → ∀ e ∈ F, ∀ (p q : List (Finset ℕ × Option ℕ)), t = p ++ q → ∀ b ∈ burn e p, b ∈ p ∧ reach e b := by
  intro F heads valid model cert used edge reach burn live t _ ht e he p q eq
  have sub : ∀ c ∈ p, c ∈ F := by
    intro c hc
    rw [← ht, eq]
    simp [hc]
  clear eq ht
  induction p using List.reverseRecOn with
  | nil => simp [burn]
  | append_singleton p c ih =>
    have hp := ih (fun a ha => sub a (by simp [ha]))
    have hc := sub c (by simp)
    intro b hb
    simp only [burn, List.foldl_append, List.foldl_cons, List.foldl_nil] at hb
    split at hb
    · rename_i h
      rcases Finset.mem_insert.mp hb with rfl | hb
      · refine ⟨by simp, ?_⟩
        rcases h with h | ⟨a, ha, v, hv, hav⟩
        · subst b
          exact Relation.ReflTransGen.refl
        · exact (hp a ha).2.tail ⟨sub a (by simp [(hp a ha).1]), hc, v, hv, hav⟩
      · exact ⟨List.mem_append_left _ (hp b hb).1, (hp b hb).2⟩
    · exact ⟨List.mem_append_left _ (hp b hb).1, (hp b hb).2⟩
