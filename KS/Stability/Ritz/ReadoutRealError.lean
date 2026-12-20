import KS.Stability.Ritz.GridReadoutLaws

namespace KS.Stability.RitzReadoutMode

/-- Convert a certified integer cross-product comparison into an absolute
error for the two real quantities, with their own denominators. -/
theorem close_real_error {x y p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : close (x*q) (y*p) (p*q) = true) :
    |(x:ℝ)/p - (y:ℝ)/q| ≤ 1/(10:ℝ)^11 := by
  have bound : |x*q-y*p| * 10^11 ≤ p*q := of_decide_eq_true h
  have realBound : |(x:ℝ)*q-y*p| * 10^11 ≤ (p:ℝ)*q := by exact_mod_cast bound
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_sub_div _ _ pp.ne' qp.ne', abs_div, abs_of_pos (mul_pos pp qp)]
  exact (div_le_div_iff₀ (mul_pos pp qp) (by norm_num)).mpr (by simpa [mul_comm (y:ℝ) p] using realBound)

/-- The four potential channels and the two parity-dependent rank entries
at a priced cell. The fourth channel retains the constant offset. -/
theorem price_real_errors (i : ℕ) (s : ℤ) (a : RitzReadoutSum) (h g : RitzCell)
    (cert : price i s a h g = true) :
    let P := shotScale
    let B := ritzBase
    let near := fun (x p y q : ℤ) => |(x:ℝ)/p-(y:ℝ)/q| ≤ 1/(10:ℝ)^11
    near a.x P h.x B ∧ near a.y P h.y B ∧ near a.z P h.z B ∧
    near a.w P (125*h.w+B) (125*B) ∧ near (a.y*s) (P^2) h.b B ∧
    near ((128*a.x+i*a.y)*s) (128*P^2) g.b B := by
  intro P B near
  simp only [price, Bool.and_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨⟨_, cx⟩,cy⟩,cz⟩,cw⟩,ce⟩,co⟩ := cert
  have hp : 0 < P := shot_scale_pos
  have hb : 0 < B := by decide
  refine ⟨close_real_error hp hb cx, close_real_error hp hb cy, close_real_error hp hb cz, ?_, ?_, ?_⟩
  · apply close_real_error hp (mul_pos (by decide) hb)
    change close (a.w*(125*B)) ((125*h.w+B)*P) (P*(125*B)) = true
    simpa only [P, B, mul_assoc, mul_comm, mul_left_comm] using cw
  · apply close_real_error (sq_pos_of_pos hp) hb
    simpa only [P, B, pow_two, mul_assoc] using ce
  · apply close_real_error (mul_pos (by decide) (sq_pos_of_pos hp)) hb
    simpa only [P, B, pow_two, mul_assoc] using co

end KS.Stability.RitzReadoutMode
