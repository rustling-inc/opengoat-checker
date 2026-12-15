import Mathlib

theorem OG.S947a11b901ce96eb26c0d832d2b7d62f : ∀ n : ℕ, 2 ≤ n →
  let cost := fun t : ℕ => (t : ℝ) * ((t : ℝ) - 1)
  let B := cost (n / 2) + cost (n - n / 2)
  let slope := fun k : ℕ => (B - cost k) / ((n : ℝ) - k)
  let err := fun k : ℕ => B / ((n : ℝ) * ((n : ℝ) - 1 + slope k))
  let one := fun (M : Fin n → Fin n → Bool) =>
    ∃ (send : Fin n → Bool) (recv : Fin n → Bool → Bool),
      (∀ i j, M i j = recv j (send i)) ∨ (∀ i j, M i j = recv i (send j))
  let feasible := fun ε : ℝ =>
    ∃ (r : ℕ) (p : Fin r → ℝ) (M : Fin r → Fin n → Fin n → Bool),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧ (∀ s, one (M s)) ∧
      (∀ i, (∑ s, if M s i i then 0 else p s) ≤ ε) ∧
      (∀ i j, i ≠ j → (∑ s, if M s i j then p s else 0) ≤ ε)
  ∀ k : ℕ, k < n → (∀ j : ℕ, j < n → slope j ≤ slope k) → ∀ ε : ℝ, feasible ε → err k ≤ ε := by
  intro n hn cost B slope err one feasible k hk hmax ε hf
  obtain ⟨r,p,M,hp,psum,ho,hd,hoff⟩ := hf
  let l := slope k
  have bn : 0 ≤ B := by
    have h1 : (1:ℝ) ≤ ↑(n/2) := by exact_mod_cast (show 1 ≤ n/2 by omega)
    have h2 : (1:ℝ) ≤ ↑(n-n/2) := by exact_mod_cast (show 1 ≤ n-n/2 by omega)
    unfold B cost
    exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith))
  have ln : 0 ≤ l := le_trans (by simpa [slope,cost] using div_nonneg bn (Nat.cast_nonneg (α := ℝ) n)) (hmax 0 (by omega))
  have base (j : ℕ) (hj : j ≤ n) : B ≤ cost j + (n-j:ℝ)*l := by
    rcases hj.eq_or_lt with h|h
    · subst j
      simp only [sub_self, zero_mul, add_zero]
      unfold B cost
      rw [Nat.cast_sub (by omega : n/2 ≤ n)]
      nlinarith [show (↑(n/2):ℝ) ≤ n by exact_mod_cast (show n/2 ≤ n by omega)]
    · have h' := (div_le_iff₀ (by exact_mod_cast (show (0:ℝ) < (n:ℝ)-j from sub_pos.mpr (by exact_mod_cast h)) : (0:ℝ) < (n:ℝ)-j)).mp (hmax j h)
      change B - cost j ≤ l * _ at h'
      linarith
  have bound (a b : ℕ) (h : a+b=n) :
      B ≤ a * min ((a:ℝ)-1) l + b * min ((b:ℝ)-1) l := by
    have hab : (a:ℝ)+b=n := by exact_mod_cast h
    rcases le_total ((a:ℝ)-1) l with ha|ha <;> rcases le_total ((b:ℝ)-1) l with hb|hb
    · rw [min_eq_left ha, min_eq_left hb]
      unfold B cost
      rw [Nat.cast_sub (by omega : n/2 ≤ n)]
      rcases le_or_gt a (n/2) with H|H
      · have x : (a:ℝ) ≤ ↑(n/2) := by exact_mod_cast H
        have y : (↑(n/2):ℝ) ≤ b := by exact_mod_cast (show n/2 ≤ b by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
      · have x : (b:ℝ) ≤ ↑(n/2) := by exact_mod_cast (show b ≤ n/2 by omega)
        have y : (↑(n/2):ℝ) ≤ a := by exact_mod_cast H.le
        nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
    · rw [min_eq_left ha, min_eq_right hb, show (b:ℝ) = n - (a:ℝ) by linarith]
      exact base a (by omega)
    · rw [min_eq_right ha, min_eq_left hb, add_comm, show (a:ℝ) = n - (b:ℝ) by linarith]
      exact base b (by omega)
    · rw [min_eq_right ha, min_eq_right hb, ← add_mul, hab]
      simpa [cost] using base 0 (by omega)
  let U := (Finset.univ : Finset (Fin n))
  let loss := fun (N : Fin n → Fin n → Bool) (j i : Fin n) =>
    if i = j then (if N j j then (0:ℝ) else l) else if N i j then (1:ℝ) else 0
  have det (N : Fin n → Fin n → Bool) (send : Fin n → Bool) (recv : Fin n → Bool → Bool)
      (hm : ∀ i j, N i j = recv j (send i)) : B ≤ ∑ j, ∑ i, loss N j i := by
    let S := fun b : Bool => U.filter fun i => send i = b
    have part (f : Fin n → ℝ) : ∑ j, f j = ∑ j ∈ S true, f j + ∑ j ∈ S false, f j := by
      unfold S U
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases send i <;> simp
    have cnt : (S true).card + (S false).card = n := by
      have hh := part (fun _ => 1)
      simp at hh
      exact_mod_cast hh.symm
    rw [part]
    apply le_trans (bound _ _ cnt)
    have each (b : Bool) : (S b).card * min ((↑(S b).card:ℝ)-1) l ≤ ∑ j ∈ S b, ∑ i, loss N j i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have pos (i : Fin n) : 0 ≤ loss N j i := by unfold loss; split_ifs <;> first | exact ln | norm_num
      cases h : recv j b with
      | false =>
        apply le_trans (min_le_right _ _)
        have hh := Finset.single_le_sum (f := loss N j) (fun i _ => pos i) (Finset.mem_univ j)
        simpa [loss, hm, hj', h] using hh
      | true =>
        apply le_trans (min_le_left _ _)
        calc
          _ = ∑ _i ∈ (S b).erase j, (1:ℝ) := by
            simp [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j,hj⟩ : 1 ≤ (S b).card)]
          _ = ∑ i ∈ (S b).erase j, loss N j i := by
            apply Finset.sum_congr rfl
            intro i hi
            obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
            simp [loss, hne, hm, (Finset.mem_filter.mp hi).2, h]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)
    exact add_le_add (each true) (each false)
  have lower (s : Fin r) : B ≤ ∑ j, ∑ i, loss (M s) j i := by
    obtain ⟨a,b,h|h⟩ := ho s
    · exact det _ a b h
    · rw [Finset.sum_comm]
      convert det (fun i j => M s j i) a b (fun i j => h j i) using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : i = j
      · subst j; simp [loss]
      · simp [loss, he, Ne.symm he]
  have en : (1:ℝ) < n := by exact_mod_cast hn
  change B / ((n:ℝ) * (n - 1 + l)) ≤ ε
  apply (div_le_iff₀ (mul_pos (by linarith : (0:ℝ)<n) (by linarith : (0:ℝ)<n-1+l))).mpr
  calc
    B = ∑ s, p s * B := by rw [← Finset.sum_mul, psum, one_mul]
    _ ≤ ∑ s, p s * ∑ j, ∑ i, loss (M s) j i := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (lower s) (hp s)
    _ = ∑ j, ∑ i, ∑ s, p s * loss (M s) j i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, if i = j then ε*l else ε := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = j
      · subst i
        simpa [loss, Finset.sum_mul, ite_mul, mul_ite] using mul_le_mul_of_nonneg_right (hd j) ln
      · simpa [loss,h,mul_ite] using hoff i j h
    _ = _ := by
      have eq (j : Fin n) : (∑ i : Fin n, if i = j then ε*l else ε) = ε*l + ((n:ℝ)-1)*ε := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl]
        congr 1
        rw [Finset.sum_congr rfl (g := fun _ => ε) (fun i hi => if_neg (Finset.mem_erase.mp hi).1)]
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
      simp_rw [eq]
      simp
      ring
