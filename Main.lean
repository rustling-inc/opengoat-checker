import Mathlib
import PEqualNP.Defs.Search
import PEqualNP.Defs.ProofComplexity

theorem OG.S0b075b70fb42d9b713000655c414a8c0 : open Classical PEqualNP.Search in ∀ F : CNF, let pick := fun {α : Type} (s : Finset α) (p : α → Prop) => @Finset.filter α p (fun _ => Classical.propDecidable _) s; let X := (F.flatten.map Prod.fst).toFinset; let I := (↥X ⊕ Fin F.length); let C := fun i : Fin F.length => F.get i; let D : I → ℕ := Sum.elim (fun _ => 2) (fun i => (C i).length); let V := (Finset.univ : Finset I).biUnion (fun t => (Finset.range (D t)).image (fun j => (t,j))); let R := fun (x : ↥X) (b : ℕ) (i : Fin F.length) (j : ℕ) => ∀ k : Fin (C i).length, k.val ≤ j → ((C i).get k).1 = x.val → ((decide (b = 1) = ((C i).get k).2) ↔ k.val = j); let H := fun (u v : I × ℕ) => (match u.1, v.1 with | .inl x, .inr i => R x u.2 i v.2 | _, _ => True); let E := fun u v : I × ℕ => u.1 ≠ v.1 ∧ H u v ∧ H v u; let A := fun a : Finset ℕ => fun x : ℕ => decide (x ∈ a); let M := X.powerset.filter (fun a => CNF.eval (A a) F = true); let P := fun (a : Finset ℕ) (i : Fin F.length) (j : ℕ) => ∃ k : Fin (C i).length, k.val = j ∧ Literal.eval (A a) ((C i).get k) = true ∧ ∀ l : Fin (C i).length, l.val < j → Literal.eval (A a) ((C i).get l) = false; let T := fun a : Finset ℕ => pick V (fun u => match u.1 with | .inl x => u.2 = (A a x.val).toNat | .inr i => P a i u.2); let B := fun S : Finset (I × ℕ) => pick X (fun x => ∃ h : x ∈ X, ((Sum.inl (⟨x,h⟩ : ↥X) : I), 1) ∈ S); ∀ a ∈ M, (T a).card = X.card + F.length := by
  classical
  intro F pick X I C D V R H E A M P T B a ha
  have sat := (Finset.mem_filter.mp ha).2
  have ex (i : Fin F.length) : ∃ j, j < (C i).length ∧ P a i j := by
    have hh := List.all_eq_true.mp sat (F.get i) (List.get_mem F i)
    obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp hh
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hl
    have h : ∃ j : ℕ, ∃ h : j < (C i).length, PEqualNP.Search.Literal.eval (A a) ((C i).get ⟨j,h⟩) = true :=
      ⟨k.val,k.isLt,by change PEqualNP.Search.Literal.eval (A a) ((F.get i).get k) = true; rwa [hk]⟩
    obtain ⟨hj,ht⟩ := Nat.find_spec h
    refine ⟨Nat.find h,hj,⟨_,hj⟩,rfl,ht,?_⟩
    intro m hm
    exact Bool.eq_false_iff.mpr fun h' => (Nat.find_min h hm) ⟨m.isLt,h'⟩
  have uniq (i : Fin F.length) (j k : ℕ) (hj : P a i j) (hk : P a i k) : j = k := by
    obtain ⟨u,rfl,hu,hu'⟩ := hj
    obtain ⟨v,rfl,hv,hv'⟩ := hk
    rcases lt_trichotomy u.val v.val with h|h|h
    · exact absurd hu (by rw [hv' u h]; decide)
    · exact h
    · exact absurd hv (by rw [hu' v h]; decide)
  choose f hf hf' using ex
  let g : I → ℕ := Sum.elim (fun x => (A a x.val).toNat) f
  have gd (i : I) : g i < D i := by
    cases i with
    | inl x => change (A a x.val).toNat < 2; cases A a x.val <;> decide
    | inr i => exact hf i
  have eq : T a = Finset.univ.image (fun i : I => (i,g i)) := by
    ext ⟨i,j⟩
    simp only [T,pick,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq,exists_eq_left]
    constructor
    · rintro ⟨_,h⟩
      cases i with
      | inl x => exact h.symm
      | inr i => exact uniq i _ _ (hf' i) h
    · rintro rfl
      refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (gd i),rfl⟩⟩,?_⟩
      cases i with
      | inl x => rfl
      | inr i => exact hf' i
  rw [eq, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  simp [I]
