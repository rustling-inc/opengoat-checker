import Mathlib

theorem OG.S2d81c2c4123e17f2bfaf98c35605de92 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
let bad := fun r : ℕ => (P.powersetCard r).filter (fun S => r < (cone S).card)
∀ a ∈ P, ∀ d ∈ P, strictPairs = {(a,d)} →
∀ r : ℕ, bad (r+1) = (((P.erase a).erase d).powersetCard r).image (fun S => insert d S) := by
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
  intro chain independent strictPairs unrelated bad a ha d hd pair r
  have ad : (a,d) ∈ strictPairs := by rw [pair]; simp
  obtain ⟨hne,had⟩ := (Finset.mem_filter.mp ad).2
  change a ≠ d at hne
  ext S
  constructor
  · intro h
    obtain ⟨hS,hbig⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,sz⟩ := Finset.mem_powersetCard.mp hS
    have ns : ¬ cone S ⊆ S := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp ns
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    have hp : (x,y) ∈ strictPairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨pred (Finset.mem_filter.mp hxy).2 (hs hy), hs hy⟩,
       fun he => hxs (by change x = y at he; rw [he]; exact hy), hxy⟩
    rw [pair, Finset.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    refine Finset.mem_image.mpr ⟨S.erase y,Finset.mem_powersetCard.mpr ⟨?_,?_⟩, Finset.insert_erase hy⟩
    · intro z hz
      obtain ⟨ne,hz⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hs hz⟩⟩
    · rw [Finset.card_erase_of_mem hy,sz]; omega
  · intro h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs,sz⟩ := Finset.mem_powersetCard.mp hT
    have ds : d ∉ T := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    have nas : a ∉ insert d T := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne,fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hs h)).2).1 rfl⟩
    have sub : insert d T ⊆ P := Finset.insert_subset hd
      (fun z hz => (Finset.mem_erase.mp (Finset.mem_erase.mp (hs hz)).2).2)
    have size : (insert d T).card = r+1 := by rw [Finset.card_insert_of_notMem ds,sz]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨sub,size⟩,?_⟩
    rw [← size]
    exact Finset.card_lt_card ⟨incl _ sub,fun h => nas (h (Finset.mem_biUnion.mpr ⟨d,by simp,had⟩))⟩
