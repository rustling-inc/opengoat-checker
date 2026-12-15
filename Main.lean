import Mathlib

theorem OG.S3b92eb2c75005b4b5724cd6e3eb2db6c : ∀ (F : Finset (Finset ℕ × Option ℕ)),
  let A := fun X : Finset ℕ => F.filter (fun c => c.1 ⊆ X)
  let H := fun S : Finset (Finset ℕ × Option ℕ) => (S.toList.filterMap Prod.snd).toFinset
  let W := fun n : ℕ => ((fun S => A (H S))^[n]) ∅
  let Y := fun n : ℕ => (W n).image Prod.snd
  let U := fun (S : Finset (Finset ℕ × Option ℕ)) (r : Option ℕ → ℕ) =>
    S ⊆ F ∧ ∀ c ∈ S, 0 < r c.2 ∧ ∀ v ∈ c.1, some v ∈ S.image Prod.snd ∧ r (some v) < r c.2
  let L := fun p : Option ℕ → ℕ => ∀ c ∈ F, p c.2 ≤ 1 ∨ ∃ v ∈ c.1, p c.2 ≤ p (some v) + 1
  ∀ n : ℕ, (none ∈ Y (n+1) ∧ none ∉ Y n) ↔ ∃ S r, U S r ∧ L r ∧ none ∈ S.image Prod.snd ∧ r none = n+1 ∧ Set.InjOn Prod.snd (↑S : Set (Finset ℕ × Option ℕ)) := by
  classical
  intro F A H W Y U L n
  let T := Finset ℕ × Option ℕ
  have step (i : ℕ) : W (i+1) = A (H (W i)) := Function.iterate_succ_apply' _ _ _
  have mem (i : ℕ) (v : ℕ) : v ∈ H (W i) ↔ some v ∈ Y i := by
    simp [H,Y,List.mem_filterMap,Finset.mem_image]
  have mono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => simp [W]
    | succ i ih =>
      rw [step (i+1),step i]
      intro c hc
      obtain ⟨cf,sub⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨cf,?_⟩
      intro v hv
      rw [← step i,mem]
      exact Finset.image_mono _ ih ((mem i v).mp (sub hv))
  have my : Monotone Y := fun _ _ h => Finset.image_mono _ (mono h)
  have empty : Y 0 = ∅ := by simp [Y,W]
  constructor
  · rintro ⟨hn,hnot⟩
    have ex (y : Option ℕ) : ∃ i : ℕ, y ∈ Y i ∨ i = n+1 := ⟨_,Or.inr rfl⟩
    let r := fun y => Nat.find (ex y)
    have cap (y) : r y ≤ n+1 := Nat.find_min' (ex y) (Or.inr rfl)
    have spec (y) : y ∈ Y (r y) ∨ r y = n+1 := Nat.find_spec (ex y)
    have pos (y) : 0 < r y := by
      by_contra! h
      have hh := spec y
      rw [show r y = 0 by omega,empty] at hh
      simp at hh
    have minr (y i) (h : y ∈ Y i) : r y ≤ i := Nat.find_min' (ex y) (Or.inl h)
    have reached (y i) (h : y ∈ Y i) (hi : i ≤ n+1) : y ∈ Y (r y) := by
      rcases spec y with h'|h'
      · exact h'
      · rw [h']; exact my hi h
    have low : L r := by
      intro c cf
      by_contra! h
      obtain ⟨gt,all⟩ := h
      let i := r c.2 - 2
      have sub : c.1 ⊆ H (W i) := by
        intro v hv
        have hv' := all v hv
        rw [mem]
        apply my (show r (some v) ≤ i by unfold i;omega)
        exact (spec _).resolve_right (by have := cap c.2;omega)
      have hh := minr c.2 (i+1) (Finset.mem_image.mpr ⟨c,by rw [step];exact Finset.mem_filter.mpr ⟨cf,sub⟩,rfl⟩)
      unfold i at hh
      omega
    have producer (y : ↥(Y (n+1))) : ∃ c : T, c ∈ W (r y.val) ∧ c.2 = y.val :=
      Finset.mem_image.mp (reached y.val _ y.property le_rfl)
    choose f hf using producer
    let S := Finset.univ.image f
    have has (y) (h : y ∈ Y (n+1)) : y ∈ S.image Prod.snd :=
      Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨⟨y,h⟩,Finset.mem_univ _,rfl⟩,(hf ⟨y,h⟩).2⟩
    have facts (c : T) (hc : c ∈ S) : c ∈ F ∧ c.1 ⊆ H (W (r c.2 - 1)) := by
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
      have h := (hf y).1
      rw [(hf y).2]
      rw [show r y.val = r y.val - 1 + 1 by have := pos y.val; omega,step] at h
      exact Finset.mem_filter.mp h
    refine ⟨S,r,⟨fun c hc => (facts c hc).1,?_⟩,low,has _ hn,?_,?_⟩
    · intro c hc
      refine ⟨pos _,?_⟩
      intro v hv
      have h := (mem _ _).mp ((facts c hc).2 hv)
      exact ⟨has _ (my (by have := cap c.2;omega) h),lt_of_le_of_lt (minr _ _ h) (by have := pos c.2;omega)⟩
    · exact (spec none).elim (fun h => by
        have := cap none
        by_contra hh
        exact hnot (my (by omega) h)) id
    · intro a ha b hb eq
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg f (Subtype.ext (((hf u).2.symm.trans eq).trans (hf v).2))
  · rintro ⟨S,r,⟨sub,hr⟩,low,hno,rn,_⟩
    have up (i : ℕ) : ∀ y ∈ S.image Prod.snd, r y ≤ i → y ∈ Y i := by
      induction i with
      | zero =>
        intro y h hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
        exact False.elim ((not_lt_of_ge hy) (hr c hc).1)
      | succ i ih =>
        intro y h hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨c,?_,rfl⟩
        rw [step]
        refine Finset.mem_filter.mpr ⟨sub hc,?_⟩
        intro v hv
        obtain ⟨h1,h2⟩ := (hr c hc).2 v hv
        exact (mem _ _).mpr (ih _ h1 (by omega))
    refine ⟨up _ _ hno rn.le,?_⟩
    have lb (i : ℕ) : ∀ y ∈ Y i, r y ≤ i := by
      induction i with
      | zero => simp [empty]
      | succ i ih =>
        intro y hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
        rw [step] at hc
        obtain ⟨cf,hs⟩ := Finset.mem_filter.mp hc
        rcases low c cf with h|⟨v,hv,h⟩
        · omega
        · exact h.trans (Nat.add_le_add_right (ih _ ((mem _ _).mp (hs hv))) 1)
    intro h
    have := lb n none h
    omega
