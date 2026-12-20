import KS.Stability.Flanks.JumpPath
import KS.Stability.Flanks.PhysicalCenterCaps
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The measured physical midpoint inherits the same qualitative
time Lipschitz constant from its two actual moving flank samples. -/
theorem macro_flank_center_jump_window_lip {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a b rad V p epoch : ℝ} (ap : 0<a) (ab : a≤b) (rp : 0<rad) (big : 1≤rad) (v1 : 1≤V)
    (z : ℝ→ℝ) (lip : LipschitzOnWith ⟨V,zero_le_one.trans v1⟩ z (Icc a b)) :
    let lab:=fun t=>z t+p*(t-epoch)
    let mid:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (lab t)
    let U:=physicalKSHeightSlope φ hφ
    (∀ t∈Icc a b,∀ x,|x-lab t|≤2*rad → |U t x-p|≤V) →
    ∃ Km : ℝ≥0,LipschitzOnWith Km mid (Icc a b) ∧ LipschitzOnWith Km (fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (lab t)) (Icc a b) ∧ ∀ t∈Icc a b,|mid t|≤V+|p| := by
  intro lab mid U cap
  let Km:ℝ≥0:=⟨macroFlankJumpConstant*V^2/rad,div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) rp.le⟩
  let samp:=fun r (rn:r≠0) t=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rn) (lab t)) t
  have side (r : ℝ) (rn:r≠0) (er:|r|=rad) : LipschitzOnWith Km (samp r rn) (Icc a b):=by
    have H:=macro_flank_sample_path_lip φ hφ rn (er ▸ big) v1 ap ab p epoch z (fun t ht u hu=>lip.dist_le_mul t ht u hu) (by
      intro t ht x hx
      apply cap t ht x
      have q:=mul_le_mul_of_nonneg_left (show |r⁻¹*(lab t-x)|≤2 from (abs_of_nonneg (zero_le_one.trans hx.1)).trans_le hx.2) (abs_nonneg r)
      rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ rn,one_mul,er,abs_sub_comm,mul_comm rad] at q)
    simpa only [er,Km,samp,lab] using H
  have left:=side rad rp.ne' (abs_of_pos rp)
  have right:=side (-rad) (neg_ne_zero.mpr rp.ne') (by rw [abs_neg,abs_of_pos rp])
  refine ⟨Km,LipschitzOnWith.of_dist_le_mul ?_,LipschitzOnWith.of_dist_le_mul ?_,?_⟩
  · intro t ht u hu
    have L:=left.dist_le_mul t ht u hu
    have R:=right.dist_le_mul t ht u hu
    let l:=samp rad rp.ne'
    let r:=samp (-rad) (neg_ne_zero.mpr rp.ne')
    change |l t-l u|≤(Km:ℝ)*|t-u| at L
    change |r t-r u|≤(Km:ℝ)*|t-u| at R
    change |(l t+r t)/2-(l u+r u)/2|≤(Km:ℝ)*|t-u|
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp L).1,(abs_le.mp L).2,(abs_le.mp R).1,(abs_le.mp R).2]
  · intro t ht u hu
    have L:=left.dist_le_mul t ht u hu
    have R:=right.dist_le_mul t ht u hu
    let l:=samp rad rp.ne'
    let r:=samp (-rad) (neg_ne_zero.mpr rp.ne')
    change |l t-l u|≤(Km:ℝ)*|t-u| at L
    change |r t-r u|≤(Km:ℝ)*|t-u| at R
    change |(l t-r t)/2-(l u-r u)/2|≤(Km:ℝ)*|t-u|
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp L).1,(abs_le.mp L).2,(abs_le.mp R).1,(abs_le.mp R).2]
  · intro t ht
    have H:=(macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) (ap.trans_le ht.1) rp (cap t ht)).1
    have add:=abs_add_le (mid t-p) p
    rw [sub_add_cancel] at add
    exact add.trans (add_le_add H le_rfl)
theorem macro_flank_center_window_lip {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a b rad V p epoch : ℝ} (ap : 0<a) (ab : a≤b) (rp : 0<rad) (big : 1≤rad) (v1 : 1≤V)
    (z : ℝ→ℝ) (lip : LipschitzOnWith ⟨V,zero_le_one.trans v1⟩ z (Icc a b)) :
    let lab:=fun t=>z t+p*(t-epoch)
    let mid:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (lab t)
    let U:=physicalKSHeightSlope φ hφ
    (∀ t∈Icc a b,∀ x,|x-lab t|≤2*rad → |U t x-p|≤V) →
    ∃ Km : ℝ≥0,LipschitzOnWith Km mid (Icc a b) ∧ ∀ t∈Icc a b,|mid t|≤V+|p| := by
  intro lab mid U cap
  obtain ⟨K,L,_,bound⟩:=macro_flank_center_jump_window_lip (φ:=φ) (hφ:=hφ) ap ab rp big v1 z lip cap
  exact ⟨K,L,bound⟩
end KS.Stability
