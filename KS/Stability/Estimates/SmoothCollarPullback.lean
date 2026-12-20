import KS.Stability.Estimates.SmoothCellExtensionMap
import KS.Stability.Estimates.PlaneSliceAxes
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem bounded_product {f g : ℝ → ℝ} {K J A B : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith J g) (hA : ∀ x,|f x|≤A) (hB : ∀ x,|g x|≤B) :
    LipschitzWith (K*B+A*J) (fun x => f x*g x) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq]
  have F := hf.dist_le_mul x y
  have G := hg.dist_le_mul x y
  rw [Real.dist_eq] at F G
  calc
    |f x*g x-f y*g y| = |(f x-f y)*g x+f y*(g x-g y)| := by congr 1; ring
    _ ≤ |(f x-f y)*g x|+|f y*(g x-g y)| := abs_add_le .. 
    _ ≤ ((K:ℝ)*dist x y)*B+A*((J:ℝ)*dist x y) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul F (hB x) (abs_nonneg _) (by positivity)) (mul_le_mul (hA y) G (abs_nonneg _) A.property)
    _ = _ := by push_cast; ring
/-- Uniform access only to the actual protected closed rectangle. The
extension uses constant time clipping and a smooth spatial compression
which agrees with the identity near the full reference cell. -/
theorem smooth_collar_pullback {A B d : ℝ} (hAB : A≤B) (hd : 0<d)
    (q q₁ : TestPlane → ℝ) (Kx Kxx Kt : ℝ≥0)
    (hq : ContinuousOn q (Icc A B ×ˢ Icc (-d) (1+d)))
    (hs : ContinuousOn q₁ (Icc A B ×ˢ Icc (-d) (1+d)))
    (hx : ∀ t∈Icc A B,LipschitzOnWith Kx (fun y => q (t,y)) (Icc (-d) (1+d)))
    (hxx : ∀ t∈Icc A B,LipschitzOnWith Kxx (fun y => q₁ (t,y)) (Icc (-d) (1+d)))
    (ht : ∀ y∈Icc (-d) (1+d),LipschitzOnWith Kt (fun t => q (t,y)) (Icc A B))
    (hder : ∀ t∈Icc A B,∀ y∈Icc (-d) (1+d),HasDerivAt (fun z => q (t,z)) (q₁ (t,y)) y) :
    ∃ (F : TestPlane → ℝ) (M : ℝ) (X XX : ℝ≥0),Continuous F ∧ Continuous (planeY F) ∧
      (∀ z,|F z|≤M) ∧ (∀ t,LipschitzWith X (fun y => F (t,y))) ∧
      (∀ t,LipschitzWith XX (fun y => planeY F (t,y))) ∧
      (∀ y,LipschitzWith Kt (fun t => F (t,y))) ∧
      (∀ t∈Icc A B,∀ y∈Icc (0:ℝ) 1,(fun z => F (t,z))=ᶠ[𝓝 y](fun z => q (t,z))) ∧
      (∀ t∈Ioo A B,∀ y∈Icc (0:ℝ) 1,(fun r => F (r,y))=ᶠ[𝓝 t](fun r => q (r,y))) := by
  obtain ⟨f,K,J,hf,hK,hJ,hr,he⟩ := smooth_cell_extension_map d hd
  let c := fun r => (projIcc A B hAB r).val
  have ct : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have cK : LipschitzWith 1 c := LipschitzWith.projIcc hAB
  let H := fun z : TestPlane => (c z.1,f z.2)
  have hc : Continuous H := (ct.comp continuous_fst).prodMk (hf.continuous.comp continuous_snd)
  have hmem (z : TestPlane) : H z∈Icc A B ×ˢ Icc (-d) (1+d) := ⟨(projIcc A B hAB z.1).property,hr _⟩
  let F := q ∘ H
  have cf : Continuous F := hq.comp_continuous hc hmem
  have dF (z : TestPlane) : planeY F z=q₁ (H z)*deriv f z.2 := by
    exact ((hder _ (hmem z).1 _ (hr z.2)).comp z.2 ((hf.differentiable (by simp) _).hasDerivAt)).deriv
  have cs : Continuous (planeY F) := by
    rw [show planeY F=(fun z => q₁ (H z)*deriv f z.2) from funext dF]
    exact (hs.comp_continuous hc hmem).mul ((hf.continuous_deriv (by simp)).comp continuous_snd)
  have compact : IsCompact (Icc A B ×ˢ Icc (-d) (1+d)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hm⟩ := compact.exists_bound_of_continuousOn hq
  obtain ⟨N,hn⟩ := compact.exists_bound_of_continuousOn hs
  let Nbound := N.toNNReal
  refine ⟨F,M,Kx*K,(Kxx*K)*K+Nbound*J,cf,cs,fun z => hm _ (hmem z),?_,?_,?_,?_,?_⟩
  · intro t
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have H₀ := (hx (c t) (projIcc A B hAB t).property).dist_le_mul (f x) (hr x) (f y) (hr y)
    apply H₀.trans
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) Kx.property
  · intro t
    have hh : LipschitzWith (Kxx*K) (fun y => q₁ (c t,f y)) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      have H₀ := (hxx (c t) (projIcc A B hAB t).property).dist_le_mul (f x) (hr x) (f y) (hr y)
      apply H₀.trans
      rw [NNReal.coe_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) Kxx.property
    have hN (y : ℝ) : |q₁ (c t,f y)|≤Nbound := (hn _ (hmem (t,y))).trans (Real.le_coe_toNNReal N)
    simpa only [dF,H] using bounded_product hh hJ hN (fun y => norm_deriv_le_of_lipschitz (x₀ := y) hK)
  · intro y
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro r s
    have H₀ := (ht (f y) (hr y)).dist_le_mul (c r) (projIcc A B hAB r).property (c s) (projIcc A B hAB s).property
    exact H₀.trans (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul] using cK.dist_le_mul r s) Kt.property)
  · intro t ht y hy
    have ht' : c t=t := congrArg Subtype.val (projIcc_of_mem hAB ht)
    filter_upwards [he y hy] with z hz
    change q (c t,f z)=q (t,z)
    rw [ht',hz]; rfl
  · intro t ht y hy
    have hy' : f y=y := (he y hy).eq_of_nhds
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr'
    have hR : c r=r := congrArg Subtype.val (projIcc_of_mem hAB hr')
    change q (c r,f y)=q (r,y)
    rw [hR,hy']
end KS.Stability