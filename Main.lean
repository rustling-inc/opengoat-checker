import Mathlib

theorem OG.S7287e12b7339be8357a83695448c24c7 : let J := Option (Fin 3)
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
∀ (s : W → ℚ) (f : T), short s → live f → law s f →
  ∃ g : G, factors f g ∧ (∀ a, g false a red = 1 ∧ g true a red = tau f) ∧
  ∀ h : G, factors f h → (∀ a, h false a red = 1 ∧ h true a red = tau f) →
    ∀ p a b, ok [a,b] → h p a b = g p a b := by
  intro J W red ok ph pre T G live short law front middle back diamond pad pair tau canon unitG factors s f hs hf hl
  have hp : pad f := by
    intro p a b c d h
    let u := pre p
    have len : u.length ≤ 1 := by cases p <;> decide
    have phase : ph u = p := by cases p <;> simp [ph,u,pre,W]
    have ph1 : ph (u ++ [a]) = !p := by cases p <;> simp [ph,u,pre,W]
    have ph2 : ph (u ++ [a,b]) = p := by cases p <;> simp [ph,u,pre,W]
    have full : ok (u ++ [a,b,c,d,red,red]) := by
      cases p <;> simpa [u,pre,ok,red,List.filter_cons] using h
    have sub (w : W) (hw : w.Sublist ([a,b,c,d,red,red] : W)) : ok (u ++ w) :=
      ((hw.append_left u).filter (fun x => x.isNone)).length_le.trans full
    have base := sub [a,red] (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have nz := hs _ base (by simp [W];omega)
    have l := hl u [red,red] a b c d (by omega) (by decide) (by simpa [W,List.append_assoc] using full)
    have m := hl (u ++ [a]) [red] b c d red (by simp [W];omega) (by decide) (by simpa [W,List.append_assoc] using full)
    have r := hl (u ++ [a,b]) [] c d red red (by simp [W];omega) (by decide) (by simpa [W,List.append_assoc] using full)
    have ll := hl u [] a d red red (by omega) (by decide) (by rw [List.append_nil]; exact sub _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    have mm := hl u [] a b red red (by omega) (by decide) (by rw [List.append_nil]; exact sub _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    have rr := hl u [] a b c red (by omega) (by decide) (by rw [List.append_nil]; exact sub _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    rw [ph1] at m
    rw [ph2] at r
    simp [W,phase,List.append_assoc,List.append_nil,List.cons_append,List.nil_append] at l m r ll mm rr
    rw [ll,← mul_assoc] at l
    rw [mm,← mul_assoc] at m
    rw [rr,← mul_assoc] at r
    exact ⟨mul_right_cancel₀ nz (l.symm.trans m), mul_right_cancel₀ nz (l.symm.trans r)⟩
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
  refine ⟨canon f,fac,?_,?_⟩
  · intro a
    exact ⟨by change pair f false a red / tau f = 1; rw [norm,div_self tn], norm true a⟩
  intro g hg hn p a b h
  have t := hg.2 p a b red red (by simpa [ok,red,List.filter_cons] using h)
  change pair f p a b * g p a red = _ at t
  cases p
  · change g false a b = pair f false a b / tau f
    rw [eq_div_iff tn]
    simpa [(hn a).1,(hn b).2,(hn red).1] using t.symm
  · change g true a b = pair f true a b
    apply mul_right_cancel₀ tn
    simpa [(hn a).2,(hn b).1,(hn red).2] using t.symm
