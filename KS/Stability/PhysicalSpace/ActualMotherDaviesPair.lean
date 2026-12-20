import KS.Stability.PhysicalSpace.ActualForwardReservedGraph

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem exp_cancel_pair (β : ℝ) (p g : CellL2) :
    inner ℝ p g=inner ℝ (cellExp β p) (cellExp (-β) g) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae (cellExpC β) p,
    cell_mulC_ae (cellExpC (-β)) g] with x hp hg
  change inner ℝ (p x) (g x)=inner ℝ ((cellMulC (cellExpC β) p) x)
    ((cellMulC (cellExpC (-β)) g) x)
  rw [hp,hg]
  simp only [Real.inner_apply,cellExpC,ContinuousMap.coe_mk]
  have he : Real.exp (β*x)*Real.exp (-β*x)=1 := by
    rw [← Real.exp_add,show β*x+ -β*x=0 by ring,Real.exp_zero]
  calc _ = (Real.exp (β*x)*Real.exp (-β*x))*(p x*g x) := by rw [he,one_mul]
       _ = _ := by ring

/-- The multiplier price depends only on the actual support, not on its
maximum on the rest of the mother interval. -/
theorem exp_support_norm (β a : ℝ) (p : CellL2)
    (h : ∀ᵐ y ∂cellMeasure,p y≠0 → β*y≤a) :
    ‖cellExp β p‖≤Real.exp a*‖p‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cell_mulC_ae (cellExpC β) p,h] with y hp hy
  change ‖(cellMulC (cellExpC β) p) y‖≤_
  rw [hp,norm_mul]
  change |Real.exp (β*y)| * ‖p y‖≤Real.exp a*‖p y‖
  rw [abs_of_pos (Real.exp_pos _)]
  by_cases hz : p y=0
  · simp only [hz,norm_zero,mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hy hz)) (norm_nonneg _)

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- A true clamped endpoint estimate with independent L² source and receiver.
The support hypotheses are only a.e. on the actual reference mother cell.
The final endpoint is the genuine weak endpoint T. -/
theorem actual_mother_davies_pair (hs : 0<s) (hd : 0<d)
    (β k a b : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (g : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,f y≠0 → β*y≤a)
    (hg : ∀ᵐ y ∂cellMeasure,g y≠0 → b≤β*y) :
    |inner ℝ (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩) g|≤
      Real.exp (129*k^4*T.val/2+a-b)*‖f‖*‖g‖ := by
  let θ := projIcc 0 T.val T.property
  let p := W.path (θ T.val)
  let Z := fixedWeightCurvature W (cellExpC β)
    (β • cellExpC β) (β^2 • cellExpC β)
  have H := actual_forward_reserved_graph W hs hd β k hk hβ hU T.val ⟨T.property,le_rfl⟩
  have hD : 0≤∫ r in (0:ℝ)..T.val,d⁻¹^4*‖Z r‖^2+
      k^4*‖cellExp β (W.path (θ r))‖^2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict T.property
      (Eventually.of_forall (fun _ => by positivity))
  have hrate : (Real.exp (129*k^4*T.val/2))^2=Real.exp ((128*k^4+k^4)*T.val) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hn : ‖cellExp β p‖≤‖cellExp β f‖*Real.exp (129*k^4*T.val/2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mp
    rw [mul_pow,hrate]
    change ‖cellExp β p‖^2+_≤_ at H
    linarith only [H,hD]
  have hfN := exp_support_norm β a f hf
  have hgN := exp_support_norm (-β) (-b) g (hg.mono (by intro y hy hz; nlinarith only [hy hz]))
  have hpair := abs_real_inner_le_norm (cellExp β p) (cellExp (-β) g)
  have hright : ‖cellExp β p‖*‖cellExp (-β) g‖≤
      (Real.exp a*‖f‖*Real.exp (129*k^4*T.val/2))*(Real.exp (-b)*‖g‖) := by
    apply mul_le_mul
      (hn.trans (mul_le_mul_of_nonneg_right hfN (Real.exp_pos _).le)) hgN (norm_nonneg _)
    positivity
  have hcoef : (Real.exp a*‖f‖*Real.exp (129*k^4*T.val/2))*(Real.exp (-b)*‖g‖)=
      Real.exp (129*k^4*T.val/2+a-b)*‖f‖*‖g‖ := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
    ring
  have hres := hpair.trans hright
  rw [hcoef,← exp_cancel_pair] at hres
  have ht : θ T.val=⟨T.val,⟨T.property,le_rfl⟩⟩ := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  dsimp only [p] at hres
  rw [ht] at hres
  exact hres

/-- Physical coordinates. The distance is measured after transporting the
receiver back by the actual mother speed; a laboratory-fixed distance has
the additional explicit σ v T displacement. -/
theorem actual_mother_davies_physical_pair (hs : 0<s) (hd : 0<d)
    (κ k σ a b : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k) (hσ : |σ|=1)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (g : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,f y≠0 → σ*(left+d*y)≤a)
    (hg : ∀ᵐ y ∂cellMeasure,g y≠0 → b≤σ*(left+v*T.val+d*y)) :
    |inner ℝ (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩) g|≤
      Real.exp (129*k^4*T.val/2-κ*(b-a-σ*v*T.val))*‖f‖*‖g‖ := by
  have hβ : |σ*κ*d|≤d*k := by
    rw [abs_mul,abs_mul,hσ,abs_of_nonneg hκ,abs_of_pos hd,one_mul,mul_comm κ d]
    exact mul_le_mul_of_nonneg_left hκk hd.le
  have HF : ∀ᵐ y ∂cellMeasure,f y≠0 → (σ*κ*d)*y≤κ*(a-σ*left) := by
    filter_upwards [hf] with y hy
    intro hz
    have H := mul_le_mul_of_nonneg_left (hy hz) hκ
    nlinarith only [H]
  have HG : ∀ᵐ y ∂cellMeasure,g y≠0 → κ*(b-σ*(left+v*T.val))≤(σ*κ*d)*y := by
    filter_upwards [hg] with y hy
    intro hz
    have H := mul_le_mul_of_nonneg_left (hy hz) hκ
    nlinarith only [H]
  have H := actual_mother_davies_pair W hs hd (σ*κ*d) k (κ*(a-σ*left))
    (κ*(b-σ*(left+v*T.val))) hk hβ hU g HF HG
  rw [show 129*k^4*T.val/2+κ*(a-σ*left)-κ*(b-σ*(left+v*T.val))=
    129*k^4*T.val/2-κ*(b-a-σ*v*T.val) by ring] at H
  exact H

end KS.Stability
