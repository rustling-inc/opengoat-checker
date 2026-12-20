import Mathlib

theorem OG.Sf66ce10e1cb54c427a0da468afc5ef17 : ∀ (m : ℕ), let n := m+1; let d := n*n; let s := (m*d+m)*d; let r := s-1; let w := m*d*d-1; 2*(d*d*d + d*(d-1)*r + n*m*w) ≤ 2*n*d*d*d*d := by
  intro m n d s r w
  have hd : 1 ≤ d := by unfold d n; nlinarith
  have cut : d * (d-1) * s + d * s = d*d*s := by
    have h := Nat.sub_add_cancel hd
    calc
      _ = d * ((d-1)+1) * s := by ring
      _ = _ := by rw [h]
  have eq : d*d*d + d*(d-1)*s + n*m*(m*d*d) + d*d*(m^4+3*m^3+4*m^2+3*m) = n*d*d*d*d := by
    suffices he : d*d*d + d*(d-1)*s + n*m*(m*d*d) + d*d*(m^4+3*m^3+4*m^2+3*m) + d*s = n*d*d*d*d + d*s by exact Nat.add_right_cancel he
    rw [show d*d*d + d*(d-1)*s + n*m*(m*d*d) + d*d*(m^4+3*m^3+4*m^2+3*m) + d*s =
      d*d*d + (d*(d-1)*s+d*s) + n*m*(m*d*d) + d*d*(m^4+3*m^3+4*m^2+3*m) by ring, cut]
    unfold s d n
    ring
  have h1 := Nat.mul_le_mul_left (d*(d-1)) (Nat.sub_le s 1)
  have h2 := Nat.mul_le_mul_left (n*m) (Nat.sub_le (m*d*d) 1)
  unfold r w
  nlinarith only [h1,h2,eq,Nat.zero_le (d*d*(m^4+3*m^3+4*m^2+3*m))]
