import Mathlib

theorem OG.S8a99a4d9a31dd1e03d07d12b8dcdea5c : ∀ (F : Finset (Finset ℕ × Option ℕ)),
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
independent → ∀ r b : ℕ, M r b = Nat.choose P.card r * Nat.choose (F.card - r) b := by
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
  intro chain independent strictPairs unrelated bad hi r b
  have eq (D : Finset T) (hd : D ⊆ F) : P \ lost D t = P \ D := by
    ext x
    simp only [Finset.mem_sdiff]
    apply and_congr_right
    intro hx
    apply not_congr
    constructor
    · intro h
      obtain ⟨e,he,hb⟩ := Finset.mem_biUnion.mp h
      have re := (src e t (fun c => (mem c).mp) x hb).2
      rwa [← hi e (pred re hx) x hx re]
    · intro h
      exact Finset.mem_biUnion.mpr ⟨x,h,seed x t ((mem x).mpr (hd h))⟩
  let f := fun (D S : Finset T) => if Disjoint D S then (1:ℕ) else 0
  have cnt (U V : Finset T) (k : ℕ) :
      (∑ S ∈ U.powersetCard k, f V S) = Nat.choose (U \ V).card k := by
    rw [← Finset.card_powersetCard]
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    congr 1
    ext S
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.disjoint_left,
      Finset.subset_iff,Finset.mem_sdiff]
    grind
  unfold M
  calc
    _ = ∑ D ∈ F.powersetCard b, ∑ S ∈ P.powersetCard r, f D S := by
      apply Finset.sum_congr rfl
      intro D hd
      rw [cnt,countK,eq D (Finset.mem_powersetCard.mp hd).1]
    _ = _ := by
      rw [Finset.sum_comm]
      have h (S : Finset T) (hs : S ∈ P.powersetCard r) :
          (∑ D ∈ F.powersetCard b, f D S) = Nat.choose (F.card-r) b := by
        obtain ⟨hs,sz⟩ := Finset.mem_powersetCard.mp hs
        have sub : S ⊆ F := fun c h => (Finset.mem_filter.mp (hs h)).1
        rw [← sz,← Finset.card_sdiff_of_subset sub,← cnt]
        exact Finset.sum_congr rfl fun D _ => by unfold f; split_ifs with h h <;> first | rfl | exact absurd h.symm (by assumption) | grind [disjoint_comm]
      rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_powersetCard,smul_eq_mul]
