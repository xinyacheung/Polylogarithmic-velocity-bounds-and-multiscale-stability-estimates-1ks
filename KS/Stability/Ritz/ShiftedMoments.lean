import KS.Stability.Ritz.LaplaceMoments
open Complex Set MeasureTheory
namespace KS.Stability
theorem ritz_translate_Ioi (g : ℝ→ℂ) (x : ℝ) :
    (∫ t in Ioi x,g t)=∫ t in Ioi (0:ℝ),g (t+x) := by
  let f:=fun t : ℝ=>t+x
  have E : f ⁻¹' Ioi x=Ioi 0 := by ext t;simp [f]
  have P : MeasurePreserving f volume volume := measurePreserving_add_right volume x
  have M : MeasurableEmbedding f := (Homeomorph.addRight x).measurableEmbedding
  simpa only [E,f] using (P.setIntegral_preimage_emb M g (Ioi x)).symm
theorem ritz_shifted_moment {b : ℂ} (hb : 0<b.re) (x : ℝ) (j : ℕ) :
    (∫ t in Ioi x,((t-x:ℝ):ℂ)^j*Complex.exp (-b*t))=Complex.exp (-b*x)*(j.factorial:ℂ)/b^(j+1) := by
  rw [ritz_translate_Ioi]
  have I (u : ℝ) : (((u+x-x:ℝ):ℂ)^j*Complex.exp (-b*(u+x:ℝ)))=Complex.exp (-b*x)*ritzLaplace b j u := by
    rw [add_sub_cancel_right];push_cast;rw [mul_add,Complex.exp_add];unfold ritzLaplace;ring
  simp_rw [I];rw [integral_const_mul,ritz_laplace_moment hb];ring
end KS.Stability
