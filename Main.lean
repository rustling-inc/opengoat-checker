import Mathlib

theorem OG.S7d3c4728dd7fd67a75f9abbcf6d309fc : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
∀ k b : ℕ, 0 < b → k+b ≤ F.card → ∀ S ∈ P.powersetCard k, cone S = S → S ≠ pre k → ∃ D ∈ tails k b, D ∉ avoid k b := by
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
  have src (e : T) (p : List T) (hp : ∀ c ∈ p, c ∈ F) (b : T) (hb : b ∈ burn e p) :
      b ∈ F ∧ reach e b := by
    induction p using List.reverseRecOn generalizing b with
    | nil => simp [burn] at hb
    | append_singleton p d ih =>
      have hd := hp d (by simp)
      have hi := ih (fun c h => hp c (by simp [h]))
      simp only [burn,List.foldl_append,List.foldl_cons,List.foldl_nil] at hb
      split at hb
      · rename_i h
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨hd,?_⟩
          rcases h with h | ⟨a,ha,hv⟩
          · subst b; exact Relation.ReflTransGen.refl
          · exact (hi a ha).2.tail ⟨(hi a ha).1,hd,hv⟩
        · exact hi b hb
      · exact hi b hb
  have seed (e : T) (p : List T) (he : e ∈ p) : e ∈ burn e p := by
    induction p using List.reverseRecOn with
    | nil => simp at he
    | append_singleton p d ih =>
      simp only [burn,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with he | rfl
      · split
        · exact Finset.mem_insert_of_mem (ih he)
        · exact ih he
      · simp
  have countK (D : Finset T) : (keep D t).card = (P \ lost D t).card := by
    have lf (b) (h : b ∈ lost D t) : b ∈ F := by
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp h
      exact (src e t (fun c => (mem c).mp) b he).1
    have inj {x y : T} (hx : x ∈ F) (hy : y ∈ F) (he : x.2 = y.2) : x = y :=
      List.inj_on_of_nodup_map ht.2.1 ((mem x).mpr hx) ((mem y).mpr hy) he
    symm
    apply Finset.card_bij (fun b _ => b.2.getD 0)
    · intro b hb
      obtain ⟨hp,hl⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hf',hn⟩ := Finset.mem_filter.mp hp
      have eq : b.2 = some (b.2.getD 0) := by cases h : b.2 <;> simp_all only [ne_eq,not_true_eq_false,Option.getD_some] 
      refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨b,(mem b).mpr hf',eq⟩),?_⟩
      intro h
      obtain ⟨a,ha,hav⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
      have hla := Finset.mem_toList.mp ha
      exact hl (inj (lf a hla) hf' (hav.trans eq.symm) ▸ hla)
    · intro x hx y hy he
      obtain ⟨fx,nx⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
      obtain ⟨fy,ny⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
      apply inj fx fy
      cases ex : x.2 <;> cases ey : y.2 <;> simp_all only [ne_eq,not_true_eq_false,Option.getD_some,Option.some.injEq]
    · intro v hv
      obtain ⟨h,hl⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨b,hb,hv⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp h)
      refine ⟨b,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(mem b).mp hb,by simp [hv]⟩,?_⟩,by simp [hv]⟩
      intro hbl
      exact hl (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨b,Finset.mem_toList.mpr hbl,hv⟩))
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
  intro pos pre barrier tails avoid k b hb hk S hs hcone hne
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hs
  have sf : S ⊆ F := fun c h => (Finset.mem_filter.mp (sub h)).1
  have pc : (pre k).card = k := early k (by omega)
  have no : ¬ pre k ⊆ S := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨a,ha,na⟩ := Set.not_subset.mp no
  have ma : a ∈ F \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,na⟩
  obtain ⟨D,ad,ds,dc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr ma) (show ({a} : Finset T).card ≤ b by rw [Finset.card_singleton]; omega)
    (by rw [Finset.card_sdiff_of_subset sf]; omega)
  refine ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun c h => (Finset.mem_sdiff.mp (ds h)).1,dc⟩,?_⟩,?_⟩
  · rw [countK,← sz]
    apply Finset.card_le_card
    intro c hc
    refine Finset.mem_sdiff.mpr ⟨sub hc,?_⟩
    intro h
    obtain ⟨e,he,hb⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ef,ne⟩ := Finset.mem_sdiff.mp (ds he)
    apply ne
    rw [← hcone]
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨ef,(src e t (fun z => (mem z).mp) c hb).2⟩⟩
  · intro h
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h).1 (ad (Finset.mem_singleton_self a)))).2 ha
