import Mathlib

theorem OG.S5f10694d420520c5f6baab225e6d6801 : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
let pos := fun e : Finset ℕ × Option ℕ => t.idxOf e
let pre := fun k : ℕ => P.filter (fun c => pos c < k)
let barrier := fun k : ℕ => ∀ c ∈ pre k, ∀ d ∈ P \ pre k, c ∈ down d
let tails := fun (k b : ℕ) => (F.powersetCard b).filter (fun D => k ≤ (keep D t).card)
let avoid := fun (k b : ℕ) => (F \ pre k).powersetCard b
let base := fun r b : ℕ => Nat.choose F.card (r+b+2)
let gap := fun r b : ℕ => Nat.choose (F.card-(r+b+2)+min r b) (min r b)
let layer := fun k : ℕ => (P.powersetCard k).filter (fun S => cone S ⊆ S)
let alt := fun k : ℕ => (layer k).erase (pre k)
let extra := fun k b : ℕ => tails k b \ avoid k b
let part := fun k b (S : Finset (Finset ℕ × Option ℕ)) => (F \ S).powersetCard b \ avoid k b
∀ k b : ℕ, ∀ S ∈ alt k, ∀ x ∈ pre k \ S,
((F \ S).powersetCard (b+1)).filter (fun D => x ∈ D) ⊆ part k (b+1) S ∧
(((F \ S).powersetCard (b+1)).filter (fun D => x ∈ D)).card = Nat.choose (F.card-k-1) b := by
  classical
  intro F heads valid cert used edge reach burn lost keep P down cone t ht hf hu live M
  let T := Finset ℕ × Option ℕ
  intro pos pre barrier tails avoid base gap layer alt extra part
  intro k b S hs x hx
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
  have sf : S ⊆ F := fun c h => (Finset.mem_filter.mp (sub h)).1
  obtain ⟨xp,xn⟩ := Finset.mem_sdiff.mp hx
  have xm : x ∈ F \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp xp).1).1,xn⟩
  constructor
  · intro D hd
    obtain ⟨h,hx⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_sdiff.mpr ⟨h,fun ha => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp ha).1 hx)).2 xp⟩
  · rw [← sz,← Finset.card_sdiff_of_subset sf,← Finset.card_erase_of_mem xm,← Finset.card_powersetCard]
    apply Finset.card_bij (fun D _ => D.erase x)
    · intro D hd
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hd
      obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x s,by rw [Finset.card_erase_of_mem hx,c]; omega⟩
    · intro D hd E he h
      simpa only [Finset.insert_erase (Finset.mem_filter.mp hd).2,Finset.insert_erase (Finset.mem_filter.mp he).2] using congrArg (insert x) h
    · intro D hd
      obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp hd
      have n : x ∉ D := fun h => (Finset.mem_erase.mp (s h)).1 rfl
      refine ⟨insert x D,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset xm (s.trans (Finset.erase_subset _ _)),?_⟩,by simp⟩,Finset.erase_insert n⟩
      rw [Finset.card_insert_of_notMem n,c]
