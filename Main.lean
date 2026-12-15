import Mathlib

theorem OG.S27c4a9aebcb138b60f67da2677848cad : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
let count := fun e : Finset ℕ × Option ℕ => (keep {e} t).card
let extra := fun e : Finset ℕ × Option ℕ => P.filter (fun d => pos e < pos d ∧ e ∉ down d)
∀ e ∈ F, count e = pos e + (extra e).card := by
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
  have rev (e : T) (he : e ∈ F) (c : T) (hr : reach e c) : c ∈ burn e t := by
    let step := fun (s : Finset T) (d : T) =>
      if d = e ∨ ∃ b ∈ s, ∃ v ∈ d.1, b.2 = some v then insert d s else s
    have grow (q : List T) (s : Finset T) : s ⊆ q.foldl step s := by
      induction q generalizing s with
      | nil => exact Finset.Subset.refl _
      | cons d q ih =>
        apply Finset.Subset.trans _ (ih (step s d))
        unfold step
        split <;> simp
    induction hr with
    | refl => exact seed e t ((mem e).mpr he)
    | @tail a b _ hab ih =>
      have lt := before a b hab
      obtain ⟨fa,fb,v,hv,hav⟩ := hab
      obtain ⟨p,q,eq⟩ := List.append_of_mem ((mem b).mpr fb)
      have nd := ht.2.1
      rw [eq,List.map_append] at nd
      have nb : b ∉ p := fun hy => (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem List.mem_cons_self) rfl
      have ap : a ∈ p := by
        by_contra hn
        rw [eq,List.idxOf_append_of_notMem hn,List.idxOf_append_of_notMem nb,List.idxOf_cons_self] at lt
        omega
      have an : a ∉ b :: q := fun h => (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem ap) _ (List.mem_map_of_mem h) rfl
      have aux (l : List T) (s : Finset T) (h : a ∈ l.foldl step s) : a ∈ s ∨ a ∈ l := by
        induction l generalizing s with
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
      rw [eq] at ih ⊢
      unfold burn at ih ⊢
      rw [List.foldl_append] at ih ⊢
      have hp := (aux (b :: q) (burn e p) ih).resolve_right an
      rw [List.foldl_cons]
      apply grow q (step (burn e p) b)
      have cond : b = e ∨ ∃ z ∈ burn e p, ∃ w ∈ b.1, z.2 = some w := Or.inr ⟨a,hp,v,hv,hav⟩
      unfold step
      rw [if_pos cond]
      simp
  have rel (D : Finset T) (hd : D ⊆ F) (c : T) :
      c ∈ lost D t ↔ ∃ e ∈ D, e ∈ down c := by
    simp only [lost,Finset.mem_biUnion]
    exact ⟨fun ⟨e,h,hb⟩ => ⟨e,h,Finset.mem_filter.mpr ⟨hd h,(src e t (fun z => (mem z).mp) c hb).2⟩⟩,
      fun ⟨e,h,hr⟩ => ⟨e,h,rev e (hd h) c (Finset.mem_filter.mp hr).2⟩⟩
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
  intro pos count extra e he
  unfold count
  rw [countK]
  have sub : ({e} : Finset T) ⊆ F := Finset.singleton_subset_iff.mpr he
  have eq : P \ lost {e} t = (P.filter fun d => pos d < pos e) ∪ extra e := by
    ext d
    simp only [Finset.mem_sdiff,rel _ sub,Finset.mem_singleton,exists_eq_left,Finset.mem_union,extra,Finset.mem_filter]
    constructor
    · rintro ⟨hd,h⟩
      rcases lt_trichotomy (pos d) (pos e) with lt|eq|lt
      · exact Or.inl ⟨hd,lt⟩
      · have ed := (List.idxOf_inj ((mem e).mpr he)).mp eq.symm
        subst d
        exact False.elim (h (Finset.mem_filter.mpr ⟨he,Relation.ReflTransGen.refl⟩))
      · exact Or.inr ⟨hd,lt,h⟩
    · rintro (⟨hd,lt⟩|⟨hd,_,h⟩)
      · refine ⟨hd,?_⟩
        intro hr
        rcases ord _ _ (Finset.mem_filter.mp hr).2 with rfl|h
        · exact lt_irrefl _ lt
        · exact lt_asymm lt h
      · exact ⟨hd,h⟩
  have dis : Disjoint (P.filter fun d => pos d < pos e) (extra e) :=
    Finset.disjoint_left.mpr fun d hd hx => lt_asymm (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hx).2.1
  have lt : pos e < F.card := by rw [plen]; exact List.idxOf_lt_length_iff.mpr ((mem e).mpr he)
  rw [eq,Finset.card_union_of_disjoint dis]
  exact congrArg (· + (extra e).card) (early _ lt)
