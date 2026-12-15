import Mathlib

theorem OG.S94faa1375a7dd6e998a02bd109bba1ad : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
∀ k : ℕ, (alt k).card = 1 → ∀ S ∈ alt k, (pre k \ S).card = 1 := by
  classical
  intro F heads valid cert used edge reach burn lost keep P down cone t ht hf hu live M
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
  have pred : ∀ {x y}, reach x y → y ∈ P → x ∈ P := by
    intro x y h
    induction h with
    | refl => exact id
    | tail h he ih =>
      intro _
      obtain ⟨hb,_,v,_,hv⟩ := he
      exact ih (Finset.mem_filter.mpr ⟨hb,by simp [hv]⟩)
  intro k hk S hs
  obtain ⟨ne,hsl⟩ := Finset.mem_erase.mp hs
  obtain ⟨scp,hsc⟩ := Finset.mem_filter.mp hsl
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp scp
  have sp : S ⊆ F := fun c h => (Finset.mem_filter.mp (sub h)).1
  have lt : k < F.card := by
    obtain ⟨p,d,eq,hd⟩ := ht.2.2
    have dF := (mem d).mp (by simp [eq])
    have ss : S ⊂ F := ⟨sp,fun h => (Finset.mem_filter.mp (sub (h dF))).2 hd⟩
    exact sz ▸ Finset.card_lt_card ss
  have pc : (pre k).card = k := early k lt
  have no : ¬ pre k ⊆ S := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have no' : ¬ S ⊆ pre k := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨a,ha,amin⟩ := Finset.exists_min_image _ pos (Finset.sdiff_nonempty.mpr no)
  obtain ⟨b,hb,bmax⟩ := Finset.exists_max_image _ pos (Finset.sdiff_nonempty.mpr no')
  obtain ⟨ap,an⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨bs,bn⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨aP,ak⟩ := Finset.mem_filter.mp ap
  have bk : k ≤ pos b := le_of_not_gt fun h => bn (Finset.mem_filter.mpr ⟨sub bs,h⟩)
  let U := insert a (S.erase b)
  have ul : U ∈ layer k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset aP ((Finset.erase_subset _ _).trans sub),?_⟩,?_⟩
    · have h : a ∉ S.erase b := fun h => an (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem h,Finset.card_erase_of_mem bs]
      have := Finset.card_pos.mpr ⟨b,bs⟩
      omega
    · intro c hc
      obtain ⟨d,hd,hcd⟩ := Finset.mem_biUnion.mp hc
      have re := (Finset.mem_filter.mp hcd).2
      rcases ord _ _ re with rfl|h
      · exact hd
      change pos c < pos d at h
      rcases Finset.mem_insert.mp hd with rfl|ds
      · have cp : c ∈ P := pred re aP
        have hpre : c ∈ pre k := Finset.mem_filter.mpr ⟨cp,lt_trans h ak⟩
        have cs : c ∈ S := by
          by_contra hn
          exact (not_lt_of_ge (amin c (Finset.mem_sdiff.mpr ⟨hpre,hn⟩))) h
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => bn (eq ▸ hpre),cs⟩)
      · have ds' := (Finset.mem_erase.mp ds).2
        have cs := hsc (Finset.mem_biUnion.mpr ⟨d,ds',hcd⟩)
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,cs⟩)
        intro eq
        subst c
        have np : d ∉ pre k := fun hp => (not_lt_of_ge bk) (lt_trans h (Finset.mem_filter.mp hp).2)
        exact (not_lt_of_ge (bmax d (Finset.mem_sdiff.mpr ⟨ds',np⟩))) h
  have ua : a ∈ U := by simp [U]
  have ue : U = pre k := by
    by_contra hn
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hk
    have h1 : U ∈ alt k := Finset.mem_erase.mpr ⟨hn,ul⟩
    rw [hz,Finset.mem_singleton] at h1 hs
    exact an ((h1.trans hs.symm) ▸ ua)
  apply Finset.card_eq_one.mpr
  refine ⟨a,?_⟩
  ext c
  rw [Finset.mem_singleton]
  constructor
  · intro hc
    obtain ⟨cp,cn⟩ := Finset.mem_sdiff.mp hc
    rw [← ue] at cp
    exact (Finset.mem_insert.mp cp).resolve_right (fun h => cn (Finset.mem_erase.mp h).2)
  · rintro rfl; exact ha
