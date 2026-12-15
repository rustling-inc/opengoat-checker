import Mathlib

theorem OG.S76cd4dbe8464d70909b9b275a97cb074 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
let heads := fun p : List (Finset ℕ × Option ℕ) => (p.filterMap Prod.snd).toFinset
let valid := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : (Finset ℕ × Option ℕ)) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → c ∈ F ∧ c.1 ⊆ heads p
let model := fun (G : Finset (Finset ℕ × Option ℕ)) (Y : Finset ℕ) => ∀ c ∈ G, c.1 ⊆ Y → ∃ v ∈ Y, c.2 = some v
let cert := fun t : List (Finset ℕ × Option ℕ) => valid t ∧ (t.map Prod.snd).Nodup ∧ ∃ (p : List (Finset ℕ × Option ℕ)) (d : (Finset ℕ × Option ℕ)), t = p ++ [d] ∧ d.2 = none
let used := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : Finset ℕ × Option ℕ) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → ∀ v : ℕ, c.2 = some v → ∃ d ∈ q, v ∈ d.1
let edge := fun (c d : (Finset ℕ × Option ℕ)) => c ∈ F ∧ d ∈ F ∧ ∃ v ∈ d.1, c.2 = some v
let reach := Relation.ReflTransGen edge
let burn := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => p.foldl (fun (s : Finset (Finset ℕ × Option ℕ)) c => if c = e ∨ ∃ b ∈ s, ∃ v ∈ c.1, b.2 = some v then insert c s else s) ∅
let live := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => heads p \ ((burn e p).toList.filterMap Prod.snd).toFinset
∀ (t : List (Finset ℕ × Option ℕ)), cert t → t.toFinset = F → ∀ e ∈ F, ∀ c ∈ F, c ≠ e → (c ∈ burn e t ↔ ¬ c.1 ⊆ live e t) := by
  intro F heads valid model cert used edge reach burn live t ht hf e he c hc hne
  let T := Finset ℕ × Option ℕ
  let step := fun (s : Finset T) (d : T) =>
    if d = e ∨ ∃ b ∈ s, ∃ v ∈ d.1, b.2 = some v then insert d s else s
  have grow (q : List T) (s : Finset T) : s ⊆ q.foldl step s := by
    induction q generalizing s with
    | nil => exact Finset.Subset.refl _
    | cons d q ih =>
      apply Finset.Subset.trans _ (ih (step s d))
      unfold step
      split <;> simp
  have src (p : List T) (b : T) (hb : b ∈ burn e p) :
      b ∈ p ∧ (b = e ∨ ∃ a ∈ burn e p, ∃ v ∈ b.1, a.2 = some v) := by
    induction p using List.reverseRecOn with
    | nil => simp [burn] at hb
    | append_singleton p d ih =>
      have eq : burn e (p ++ [d]) = step (burn e p) d := by unfold burn; rw [List.foldl_append]; rfl
      rw [eq] at hb ⊢
      have sub : burn e p ⊆ step (burn e p) d := grow [d] (burn e p)
      by_cases h : b ∈ burn e p
      · obtain ⟨hp, hh⟩ := ih h
        refine ⟨by simp [hp], ?_⟩
        rcases hh with hh | ⟨a, ha, hv⟩
        · exact Or.inl hh
        · exact Or.inr ⟨a, sub ha, hv⟩
      · unfold step at hb
        split at hb
        · rename_i cond
          have hd := (Finset.mem_insert.mp hb).resolve_right h
          subst d
          refine ⟨by simp, ?_⟩
          rcases cond with hh | ⟨a, ha, hv⟩
          · exact Or.inl hh
          · exact Or.inr ⟨a, sub ha, hv⟩
        · contradiction
  constructor
  · intro h sub
    obtain ⟨a, ha, v, hv, hav⟩ := ((src t c h).2.resolve_left hne)
    apply (Finset.mem_sdiff.mp (sub hv)).2
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a, Finset.mem_toList.mpr ha, hav⟩)
  · intro bad
    obtain ⟨p,q,eq⟩ := List.append_of_mem (show c ∈ t by simpa [← hf] using hc)
    have pre := (ht.1 p c q eq).2
    by_contra hn
    apply bad
    intro v hv
    have vp := pre hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · obtain ⟨d,hd,hdv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp vp)
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d, by rw [eq]; exact List.mem_append_left _ hd,hdv⟩)
    · intro lost
      obtain ⟨b,hb,hbv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp lost)
      have nd := ht.2.1
      rw [eq, List.map_append] at nd
      have dis := (List.nodup_append.mp nd).2.2
      have bp : b ∈ burn e p := by
        have aux (q' : List T) (s : Finset T) (h : b ∈ q'.foldl step s) : b ∈ s ∨ b ∈ q' := by
          induction q' generalizing s with
          | nil => exact Or.inl h
          | cons d l ih =>
            rcases ih (step s d) h with h | h
            · unfold step at h
              split at h
              · rcases Finset.mem_insert.mp h with heq | hs
                · exact Or.inr (List.mem_cons.mpr (Or.inl heq))
                · exact Or.inl hs
              · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)
        have hbt := Finset.mem_toList.mp hb
        rw [eq] at hbt
        unfold burn at hbt
        rw [List.foldl_append] at hbt
        refine (aux (c :: q) (burn e p) hbt).resolve_right ?_
        intro hq
        obtain ⟨d,hd,hdv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp vp)
        exact dis (a := some v) (List.mem_map.mpr ⟨d, hd, hdv⟩) (some v) (List.mem_map.mpr ⟨b,hq,hbv⟩) rfl
      apply hn
      rw [eq]
      unfold burn
      rw [List.foldl_append, List.foldl_cons]
      apply grow q (step (burn e p) c)
      have cond : c = e ∨ ∃ a ∈ burn e p, ∃ w ∈ c.1, a.2 = some w := Or.inr ⟨b,bp,v,hv,hbv⟩
      unfold step
      rw [if_pos cond]
      simp
