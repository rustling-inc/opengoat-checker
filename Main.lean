import Mathlib

theorem OG.S80fdaaa0312dd9f510f38531c16a7f98 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
let heads := fun p : List (Finset ℕ × Option ℕ) => (p.filterMap Prod.snd).toFinset
let valid := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : (Finset ℕ × Option ℕ)) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → c ∈ F ∧ c.1 ⊆ heads p
let cert := fun t : List (Finset ℕ × Option ℕ) => valid t ∧ (t.map Prod.snd).Nodup ∧ ∃ (p : List (Finset ℕ × Option ℕ)) (d : (Finset ℕ × Option ℕ)), t = p ++ [d] ∧ d.2 = none
let used := fun t : List (Finset ℕ × Option ℕ) => ∀ (p : List (Finset ℕ × Option ℕ)) (c : Finset ℕ × Option ℕ) (q : List (Finset ℕ × Option ℕ)), t = p ++ c :: q → ∀ v : ℕ, c.2 = some v → ∃ d ∈ q, v ∈ d.1
let edge := fun (c d : (Finset ℕ × Option ℕ)) => c ∈ F ∧ d ∈ F ∧ ∃ v ∈ d.1, c.2 = some v
let reach := Relation.ReflTransGen edge
let burn := fun (e : (Finset ℕ × Option ℕ)) (p : List (Finset ℕ × Option ℕ)) => p.foldl (fun (s : Finset (Finset ℕ × Option ℕ)) c => if c = e ∨ ∃ b ∈ s, ∃ v ∈ c.1, b.2 = some v then insert c s else s) ∅
let lost := fun (D : (Finset (Finset ℕ × Option ℕ))) (t : (List (Finset ℕ × Option ℕ))) => D.biUnion (fun e => burn e t)
let keep := fun (D : (Finset (Finset ℕ × Option ℕ))) (t : (List (Finset ℕ × Option ℕ))) => heads t \ ((lost D t).toList.filterMap Prod.snd).toFinset
let P := F.filter (fun c => c.2 ≠ none)
let down := fun c : Finset ℕ × Option ℕ => @Finset.filter _ (fun e => reach e c) (fun _ => Classical.propDecidable _) F
let cone := fun S : Finset (Finset ℕ × Option ℕ) => S.biUnion down
∀ (t : List (Finset ℕ × Option ℕ)), cert t → t.toFinset = F → used t →
let live := fun D => P \ lost D t
let M := fun (r b : ℕ) => ∑ D ∈ F.powersetCard b, Nat.choose (keep D t).card r
let chain := ∀ c ∈ P, ∀ d ∈ P, reach c d ∨ reach d c
let independent := ∀ c ∈ P, ∀ d ∈ P, reach c d → c = d
let strictPairs := (P ×ˢ P).filter (fun z => z.1 ≠ z.2 ∧ z.1 ∈ down z.2)
let unrelated := (P ×ˢ P).filter (fun z => z.1 ∉ down z.2 ∧ z.2 ∉ down z.1)
2 * strictPairs.card + unrelated.card + P.card = P.card ^ 2 := by
  classical
  intro F heads valid cert used edge reach burn lost keep P down cone t ht hf hu live M
  have pred : ∀ {x y}, reach x y → y ∈ P → x ∈ P := by
    intro x y h
    induction h with
    | refl => exact id
    | tail h he ih =>
      intro _
      obtain ⟨hb,_,v,_,hv⟩ := he
      exact ih (Finset.mem_filter.mpr ⟨hb,by simp [hv]⟩)
  have incl (S) (hs : S ⊆ P) : S ⊆ cone S := by
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hs hc)).1,Relation.ReflTransGen.refl⟩⟩
  let T := Finset ℕ × Option ℕ
  have mem (c : T) : c ∈ t ↔ c ∈ F := by rw [← hf,List.mem_toFinset]
  have before (x y : T) (h : edge x y) : t.idxOf x < t.idxOf y := by
    obtain ⟨fx,fy,v,hv,hx⟩ := h
    obtain ⟨p,q,eq⟩ := List.append_of_mem ((mem y).mpr fy)
    obtain ⟨b,hb,hbv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ((ht.1 p y q eq).2 hv))
    have bt : b ∈ t := by rw [eq]; exact List.mem_append_left _ hb
    have xb := List.inj_on_of_nodup_map ht.2.1 ((mem x).mpr fx) bt (hx.trans hbv.symm)
    have nd := ht.2.1
    rw [eq,List.map_append] at nd
    have ny : y ∉ p := fun hy => (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem (List.mem_cons_self)) rfl
    rw [eq,xb,List.idxOf_append_of_mem hb,List.idxOf_append_of_notMem ny,List.idxOf_cons_self,add_zero]
    exact List.idxOf_lt_length_iff.mpr hb
  have ord (x y : T) (h : reach x y) : x = y ∨ t.idxOf x < t.idxOf y := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ he ih =>
      have lt := before _ _ he
      rcases ih with rfl|ih
      · exact Or.inr lt
      · exact Or.inr (lt_trans ih lt)
  intro chain independent strictPairs unrelated
  let f := fun a b : T => if a ≠ b ∧ a ∈ down b then (1:ℕ) else 0
  let g := fun a b : T => if a ∉ down b ∧ b ∉ down a then (1:ℕ) else 0
  have cf : strictPairs.card = ∑ a ∈ P, ∑ b ∈ P, f a b := by
    unfold strictPairs
    rw [Finset.card_filter,Finset.sum_product]
  have cg : unrelated.card = ∑ a ∈ P, ∑ b ∈ P, g a b := by
    unfold unrelated
    rw [Finset.card_filter,Finset.sum_product]
  have diag : P.card = ∑ a ∈ P, ∑ b ∈ P, if a = b then (1:ℕ) else 0 := by simp
  have rev : strictPairs.card = ∑ a ∈ P, ∑ b ∈ P, f b a := by rw [cf,Finset.sum_comm]
  have tot : P.card ^ 2 = ∑ _a ∈ P, ∑ _b ∈ P, (1:ℕ) := by simp [sq]
  rw [tot,two_mul,cf,← cf]
  conv_lhs => lhs; lhs; lhs; rw [cf]
  rw [rev,cg]
  conv_lhs => rhs; rw [diag]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : a = b
  · subst b
    have m : a ∈ down a := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,Relation.ReflTransGen.refl⟩
    simp [f,g,m]
  have no : ¬ (a ∈ down b ∧ b ∈ down a) := by
    rintro ⟨x,y⟩
    exact (lt_asymm ((ord a b (Finset.mem_filter.mp x).2).resolve_left h)) ((ord b a (Finset.mem_filter.mp y).2).resolve_left (Ne.symm h))
  unfold f g
  split_ifs <;> grind
