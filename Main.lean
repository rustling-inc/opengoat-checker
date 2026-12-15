import Mathlib

theorem OG.S937ec3f93385aae2c3fa1115e10ad4fb : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
∀ k b : ℕ, k+b+2 ≤ F.card → ∀ S ∈ alt k, ∀ T ∈ alt k, S ≠ T →
Nat.choose (F.card-k-2) b ≤ (part k (b+2) T \ part k (b+2) S).card := by
  classical
  intro F heads valid cert used edge reach burn lost keep P down cone t ht hf hu live M
  let T := Finset ℕ × Option ℕ
  have mem (c : T) : c ∈ t ↔ c ∈ F := by rw [← hf,List.mem_toFinset]
  have nd := List.Nodup.of_map _ ht.2.1
  have plen : F.card = t.length := by rw [← hf,List.toFinset_card_of_nodup nd]
  have early (k : ℕ) (hk : k < F.card) : (P.filter (fun c => t.idxOf c < k)).card = k := by
    conv_rhs => rw [← Finset.card_range k]
    apply Finset.card_bij (fun c _ => t.idxOf c)
    · intro c hc
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
    · intro x hx y _ h
      exact (List.idxOf_inj ((mem x).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).mp h
    · intro i hi
      have il := Finset.mem_range.mp hi
      have hi' : i < t.length := by omega
      refine ⟨t[i],Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem _).mp (List.getElem_mem _),?_⟩,by rwa [nd.idxOf_getElem]⟩,nd.idxOf_getElem _ _⟩
      obtain ⟨p,d,eq,hd⟩ := ht.2.2
      intro h
      have xd := List.inj_on_of_nodup_map ht.2.1 (List.getElem_mem hi') (show d ∈ t by simp [eq]) (h.trans hd.symm)
      have ix := nd.idxOf_getElem i hi'
      rw [xd,eq,List.idxOf_append_of_notMem (by have := List.nodup_append.mp (eq ▸ nd : (p ++ [d]).Nodup); exact fun hm => this.2.2 d hm d (by simp) rfl)] at ix
      rw [eq,List.length_append,List.length_singleton] at plen
      omega
  intro pos pre barrier tails avoid base gap layer alt extra part
  intro k b hk S hs U hu ne
  obtain ⟨ss,sz⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
  obtain ⟨us,uz⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).1
  have uf : U ⊆ F := fun c h => (Finset.mem_filter.mp (us h)).1
  have pc : (pre k).card = k := early k (by omega)
  have no : ¬ pre k ⊆ U := fun sub => (Finset.mem_erase.mp hu).1 (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have no' : ¬ S ⊆ U := fun sub => ne (Finset.eq_of_subset_of_card_le sub (by omega))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp no
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp no'
  have fs : ({x,y} : Finset T) ⊆ F \ U := Finset.insert_subset
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,nx⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (ss hy)).1,ny⟩))
  obtain ⟨W,hw,ws,wz⟩ := Finset.exists_subsuperset_card_eq fs
    (show ({x,y} : Finset T).card ≤ 2 by
      by_cases h : x = y
      · simp [h]
      · simp [h]) (by rw [Finset.card_sdiff_of_subset uf]; omega)
  have ncard : ((F \ U) \ W).card = F.card-k-2 := by rw [Finset.card_sdiff_of_subset ws,Finset.card_sdiff_of_subset uf,uz,wz]
  rw [← ncard,← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun D => D ∪ W)
  · intro D hD
    obtain ⟨sd,cd⟩ := Finset.mem_powersetCard.mp hD
    have dd : Disjoint D W := Finset.disjoint_left.mpr fun c hc => (Finset.mem_sdiff.mp (sd hc)).2
    have sub : D ∪ W ⊆ F \ U := Finset.union_subset (sd.trans Finset.sdiff_subset) ws
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨sub,?_⟩,?_⟩,?_⟩
    · rw [Finset.card_union_of_disjoint dd,cd,wz]
    · intro h
      have xm : x ∈ D ∪ W := Finset.mem_union_right _ (hw (by simp))
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h).1 xm)).2 hx
    · intro h
      have ym : y ∈ D ∪ W := Finset.mem_union_right _ (hw (by simp))
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).1 ym)).2 hy
  · intro D hd E he h
    have sd := (Finset.mem_powersetCard.mp hd).1
    have se := (Finset.mem_powersetCard.mp he).1
    change D ∪ W = E ∪ W at h
    ext z
    by_cases hz : z ∈ W
    · exact iff_of_false (fun g => (Finset.mem_sdiff.mp (sd g)).2 hz) (fun g => (Finset.mem_sdiff.mp (se g)).2 hz)
    · simpa [hz] using (show z ∈ D ∪ W ↔ z ∈ E ∪ W by rw [h])
