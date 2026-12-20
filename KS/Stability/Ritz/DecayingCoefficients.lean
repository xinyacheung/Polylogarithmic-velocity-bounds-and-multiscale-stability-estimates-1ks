import KS.Stability.Ritz.QuarticPolynomial
open Set MeasureTheory
namespace KS.Stability
/-- Uniform integrable decay of the true quartic lower slots follows from
decaying wave jets. Division by the single common decay leaves a polynomial
on a compact box, including as the decay tends to zero. -/
theorem shock_ritz_decaying_coefficients {M : ℝ} (mp : 1≤M) :
    ∃ B≥(0:ℝ),∀ p a b c d δ : ℝ,0<δ → δ≤1 → |p|≤M → |a|≤M*δ → |b|≤M*δ → |c|≤M*δ → |d|≤M*δ →
    let J2:=12*p^2*a^2+4*p^3*b
    let J4:=24*a^4+144*p*a^2*b+36*p^2*b^2+48*p^2*a*c+4*p^3*d
    |(3/10)*J2|≤B*δ ∧ |-(3/40)*J4-(1/2)*a+(3/40)*(5*p^4*a)|≤B*δ := by
  let F:=fun y : Fin 6→ℝ=>(3/10:ℝ)*(12*(y 0)^2*(y 1)^2*(y 5)+4*(y 0)^3*y 2)
  let H:=fun y : Fin 6→ℝ=> -(3/40:ℝ)*(24*(y 1)^4*(y 5)^3+144*y 0*(y 1)^2*y 2*(y 5)^2+
    36*(y 0)^2*(y 2)^2*y 5+48*(y 0)^2*y 1*y 3*y 5+4*(y 0)^3*y 4)-
      (1/2:ℝ)*y 1+(3/40:ℝ)*(5*(y 0)^4*y 1)
  let box:=Icc (fun _ : Fin 6=> -M) (fun _ : Fin 6=>M)
  have f : Continuous F:=by dsimp only [F];fun_prop
  have h : Continuous H:=by dsimp only [H];fun_prop
  have m0 : 0≤M:=by linarith
  have non : box.Nonempty:=⟨fun _=>0,⟨fun _=>neg_nonpos.mpr m0,fun _=>m0⟩⟩
  obtain ⟨z,hz,maxi⟩:=isCompact_Icc.exists_isMaxOn non (f.abs.add h.abs).continuousOn
  refine ⟨|F z|+|H z|,add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  intro p a b c d δ dp d1 pb ap bp cp dd j2 j4
  let y : Fin 6→ℝ:=![p,a/δ,b/δ,c/δ,d/δ,δ]
  have divbound (x) (hx : |x|≤M*δ) : |x/δ|≤M:=by rw [abs_div,abs_of_pos dp];exact (div_le_iff₀ dp).2 hx
  have iy (i : Fin 6) : |y i|≤M:=by
    fin_cases i <;> dsimp only [y] <;> first | exact pb | exact divbound _ ap | exact divbound _ bp | exact divbound _ cp | exact divbound _ dd | exact (show |δ|≤M by rw [abs_of_pos dp];exact d1.trans mp)
  have ypos : y∈box:=⟨fun i=>(abs_le.mp (iy i)).1,fun i=>(abs_le.mp (iy i)).2⟩
  have lim : |F y|+|H y|≤|F z|+|H z|:=maxi ypos
  have left : (3/10:ℝ)*j2=F y*δ:=by dsimp [F,y,j2];field_simp
  have right : -(3/40:ℝ)*j4-(1/2:ℝ)*a+(3/40:ℝ)*(5*p^4*a)=H y*δ:=by dsimp [H,y,j4];field_simp
  rw [left,right,abs_mul (F y) δ,abs_mul (H y) δ,abs_of_pos dp]
  exact ⟨mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg _)).trans lim) dp.le,
    mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans lim) dp.le⟩
end KS.Stability
