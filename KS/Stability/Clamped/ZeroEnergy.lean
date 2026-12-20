import KS.Stability.Clamped.EllipticChain
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability

theorem elliptic_zero_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : H →L[ℝ] H) (hR : ∀ a b,inner ℝ (R a) b=inner ℝ a (R b)) (w F : ℝ → H)
    (B C k T : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hb : ∀ r,‖w r‖ ≤ B) (hc : ∀ r,‖F r‖ ≤ C)
    (hw : ∀ x,Continuous (fun r => inner ℝ (w r) x)) (hI : ∀ a b,IntervalIntegrable F volume a b)
    (h0 : w 0=0) (hEq : ∀ r ∈ Icc 0 T,R (w r)=∫ z in (0:ℝ)..r,F z)
    (hK : ∀ r ∈ Icc 0 T,2*inner ℝ (w r) (F r) ≤ k*inner ℝ (w r) (R (w r))) :
    ∀ t ∈ Icc 0 T,inner ℝ (w t) (R (w t)) ≤ 0 := by
  let E := fun r => inner ℝ (w r) (R (w r))
  have cross (u v : ℝ) : E u-E v=inner ℝ (w u+w v) (R (w u)-R (w v)) := by
    rw [inner_sub_right,inner_add_left,inner_add_left]
    have h : inner ℝ (w v) (R (w u))=inner ℝ (w u) (R (w v)) :=
      (hR (w v) (w u)).symm.trans (real_inner_comm _ _)
    dsimp [E]; rw [h]; ring
  have lip : LipschitzOnWith ⟨2*B*C,by positivity⟩ E (uIcc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [uIcc_of_le hT] at hu hv
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := u)
      (fun r _ => hc r)
    rw [Real.dist_eq,cross,← Real.norm_eq_abs]
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    have h' : ‖R (w u)-R (w v)‖ ≤ C*|u-v| := by
      rwa [hEq u hu,hEq v hv,intervalIntegral.integral_interval_sub_left (hI 0 u) (hI 0 v)]
    have hb' : ‖w u+w v‖ ≤ 2*B := (norm_add_le _ _).trans (by linarith only [hb u,hb v])
    change _ ≤ (2*B*C)*|u-v|
    simpa only [mul_assoc] using mul_le_mul hb' h' (norm_nonneg _) (by positivity)
  have ae : ∀ᵐ r : ℝ, r ∈ Ioo 0 T → HasDerivAt E (2*inner ℝ (w r) (F r)) r := by
    filter_upwards [(hI 0 T).ae_hasDerivAt_integral] with r hr hmem
    have hd := hr (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hmem) 0 (by simp)
    have hRW : HasDerivAt (fun v => R (w v)) (F r) r := hd.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) (fun v hv => hEq v (Ioo_subset_Icc_self hv)))
    exact weak_elliptic_chain R hR w r _ B hB hb (hw _).continuousAt hRW
  intro t ht
  have sub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  let a := fun r : ℝ => Real.exp (-k*r)
  have hca : ContDiff ℝ 1 a := by dsimp [a]; fun_prop
  have H := (hca.contDiffOn.absolutelyContinuousOnInterval (a := (0:ℝ)) (b := t)).mul
    (lip.absolutelyContinuousOnInterval.mono sub)
  have sign : ∫ r in (0:ℝ)..t,deriv (a*E) r ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_nonpos_of_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_of_ae ae,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := t))] with r hr hr'
    have hrt : r ∈ Ioo 0 T := ⟨hr'.1,hr'.2.trans_le ht.2⟩
    have h₁ : HasDerivAt a (a r*(-k)) r := by
      simpa only [a,id_eq,mul_one] using (((hasDerivAt_id r).const_mul (-k)).exp)
    rw [(h₁.mul (hr hrt)).deriv]
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-k*r)).le (sub_nonpos.mpr (hK r (Ioo_subset_Icc_self hrt)))
    change a r*(-k)*E r+a r*(2*inner ℝ (w r) (F r)) ≤ 0
    dsimp only [E,a]; linarith only [h]
  rw [H.integral_deriv_eq_sub] at sign
  have H0 : E 0=0 := by simp [E,h0]
  simp only [Pi.mul_apply,H0,mul_zero,sub_zero] at sign
  exact nonpos_of_mul_nonpos_right sign (Real.exp_pos _)

end KS.Stability