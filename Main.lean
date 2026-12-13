import Mathlib
import PEqualNP.Defs.Encodings

open PEqualNP.Library.Encodings

private theorem splitFrame (a b s t : List Bool) (h : frame a ++ s = frame b ++ t) :
    a = b ∧ s = t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa [frame] using h
    | cons y ys => cases y <;> simp [frame] at h
  | cons x xs ih =>
    cases b with
    | nil => cases x <;> simp [frame] at h
    | cons y ys =>
      simp only [frame, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, _, h⟩ := h
      have hh := ih ys (by simpa [frame, List.append_assoc] using h)
      exact ⟨by rw [hh.1], hh.2⟩

theorem OG.Sdbc0566d66a5472fc3b8478e8aa2e68a : open PEqualNP.Library.Encodings in
∀ (f : List Bool → List Bool), let C := fun x => frame x ++ frame (f x); ∀ (g : List Bool → List Bool) (L : List (List Bool)), encList C L = encList (fun x => frame x ++ frame (g x)) L → ∀ x ∈ L, f x = g x := by
  intro f C g L h
  have he : (L.map C).flatten = (L.map (fun x => frame x ++ frame (g x))).flatten :=
    (splitFrame _ _ [] [] (by simpa [encList] using h)).1
  clear h
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.flatten_cons, C, List.append_assoc] at he
    have hh := splitFrame _ _ _ _ (List.append_cancel_left he)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hh.1
    · exact ih hh.2 x hx
