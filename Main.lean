import Mathlib

theorem OG.S81b4993881337fba12e759f221fb8845 : let J := Option (Fin 3)
let W := List J
let red : J := some 0
let ok := fun w : W => (w.filter fun x => x.isNone).length ≤ 1
let ph := fun w : W => decide (w.length % 2 = 1)
let pre := fun p : Bool => if p then [red] else ([] : W)
let T := Bool → J → J → J → J → ℚ
let G := Bool → J → J → ℚ
let live := fun f : T => ∀ p a b c d, ok [a,b,c,d] → f p a b c d ≠ 0
let short := fun s : W → ℚ => ∀ w : W, ok w → w.length ≤ 3 → s w ≠ 0
let law := fun (s : W → ℚ) (f : T) =>
  ∀ (u v : W) (a b c d : J), u.length ≤ 3 → v.length ≤ 3 → ok (u ++ [a,b,c,d] ++ v) →
    s (u ++ [a,b,c,d] ++ v) = f (ph u) a b c d * s (u ++ [a,d] ++ v)
let front := fun (f : T) (p : Bool) (a b c d e h : J) => f p a b c d * f p a d e h
let middle := fun (f : T) (p : Bool) (a b c d e h : J) => f (!p) b c d e * f p a b e h
let back := fun (f : T) (p : Bool) (a b c d e h : J) => f p c d e h * f p a b c h
let diamond := fun f : T => ∀ (p : Bool) (a b c d e h : J), ok [a,b,c,d,e,h] →
  front f p a b c d e h = middle f p a b c d e h ∧
  front f p a b c d e h = back f p a b c d e h
let pad := fun f : T => ∀ (p : Bool) (a b c d : J), ok [a,b,c,d] →
  front f p a b c d red red = middle f p a b c d red red ∧
  front f p a b c d red red = back f p a b c d red red
let pair := fun (f : T) (p : Bool) (a b : J) => f p a b red red
let tau := fun f : T => pair f false red red
let canon := fun (f : T) (p : Bool) (a b : J) =>
  if p then pair f p a b else pair f p a b / tau f
let unitG := fun g : G => ∀ p a b, ok [a,b] → g p a b ≠ 0
let factors := fun (f : T) (g : G) => unitG g ∧
  ∀ (p : Bool) (a b c d : J), ok [a,b,c,d] →
    f p a b c d * g p a d = g p a b * g (!p) b c * g p c d
∀ f : T, live f → (pad f ↔ ∃ g : G, factors f g) := by
  intro J W red ok ph pre T G live short law front middle back diamond pad pair tau canon unitG factors f hf
  constructor
  · intro hp
    have good (p : Bool) (a b : J) (h : ok [a,b]) : pair f p a b ≠ 0 :=
      hf p a b red red (by simpa [ok,red,List.filter_cons] using h)
    have hr (a : J) : ok [a,red] := by cases a <;> simp [ok,red]
    have tn : tau f ≠ 0 := good false red red (hr red)
    have ar (p : Bool) (a : J) : pair f p a red = pair f (!p) red red := by
      have e := (hp p a red red red (by cases a <;> simp [ok,red])).1
      exact mul_right_cancel₀ (good p a red (hr a)) e
    have norm (p : Bool) (a : J) : pair f p a red = tau f := by
      rw [ar]
      cases p
      · exact ar true red
      · rfl
    have fac : factors f (canon f) := by
      constructor
      · intro p a b h
        cases p
        · exact div_ne_zero (good false a b h) tn
        · exact good true a b h
      intro p a b c d h
      have h' : ok [a,b,c,red] := by
        unfold ok at *
        simp only [List.filter_cons,List.filter_nil,red,Option.isNone_some, Bool.false_eq_true,ite_false] at h ⊢
        split_ifs at * <;> simp_all only [List.length_cons,List.length_nil] <;> omega
      have x : f p a b c d * pair f p a d = pair f p c d * f p a b c red := (hp p a b c d h).2
      have y : f p a b c red * pair f p a red = pair f (!p) b c * pair f p a b := (hp p a b c red h').1
      rw [norm] at y
      have eq : f p a b c d * pair f p a d * tau f = pair f p a b * pair f (!p) b c * pair f p c d := by
        rw [x,mul_assoc,y]; ring
      cases p <;> simp only [canon,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at eq ⊢ <;> field_simp <;> nlinarith only [eq]
    exact ⟨_,fac⟩
  rintro ⟨g,ng,fg⟩ p a b c d h
  have sub (x y z t : J) (hs : [x,y,z,t].Sublist ([a,b,c,d,red,red] : W)) : ok [x,y,z,t] := by
    apply (hs.filter (fun x => x.isNone)).length_le.trans
    simpa [ok,red,List.filter_cons] using h
  have n (x : J) (p : Bool) : g p x red ≠ 0 := ng _ _ _ (by cases x <;> simp [ok,red])
  have e := fg p a b c d h
  have i := fg p a d red red (sub _ _ _ _ (by repeat' first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil))
  have j := fg (!p) b c d red (sub _ _ _ _ (by repeat' first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil))
  have k := fg p a b red red (sub _ _ _ _ (by repeat' first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil))
  have l := fg p c d red red (sub _ _ _ _ (by repeat' first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil))
  have m := fg p a b c red (sub _ _ _ _ (by repeat' first | apply List.Sublist.cons₂ | apply List.Sublist.cons | exact List.Sublist.slnil))
  simp only [Bool.not_not] at j
  unfold front middle back
  constructor
  · apply mul_right_cancel₀ (n a p)
    rw [mul_assoc,i, mul_assoc (f (!p) b c d red),k]
    linear_combination g (!p) d red * g p red red * e - g p a b * g p red red * j
  · apply mul_right_cancel₀ (n a p)
    rw [mul_assoc,i,mul_assoc (f p c d red red),m]
    linear_combination g (!p) d red * g p red red * e - g p a b * g (!p) b c * l
