import KS.Stability.Reverse.JointLocalPhasePowers
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At a genuinely strong measured mark, the true sampled fit has a
global minimizer and every minimizer lies within half a sampling radius.
The actual waveform and cutoff carry only uniform height/variation budgets. -/
theorem reverse_joint_local_macro_phase_snapshot {κ θ j Z J I : ℝ} (hk : 0<κ)
    (θp : 0≤θ) (htθ : 2*θ<κ/12000) (hj : (211/200:ℝ)*κ<j)
    (Zn : 0≤Z) (Jn : 0≤J) (In : 0≤I) :
    ∀ᶠ V : ℝ in atTop,
    let h := (V^(-(1/3:ℝ)))^4*V^j
    let rad := h*V*V^(κ/6000)
    let c := 2*h*V
    let K := V^(1-κ/12000)
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t z p lo hi : ℝ),0<t → lo≤hi → ∀ rp : 0<rad,
    let U := physicalKSHeightSlope φ hφ t
    let Hs := fun x => physicalKSHeight φ hφ t x-p*x
    let m := physicalTwoFlankCenter φ hφ rad rp t z
    let a := physicalTwoFlankHalfJump φ hφ rad rp t z
    let k := a^(1/3:ℝ)
    V^(1-2*θ)/2≤a →
    (∀ x,|x-z|≤4*rad → |U x-p|≤V) →
    (∀ x∈Icc lo hi,∀ y∈Icc lo hi,|Hs x-Hs y|≤V*|x-y|) →
    Icc (z-4*rad) (z+4*rad)⊆Ioo (lo+4*h*V) (hi-4*h*V) →
    (∀ q∈({(z+c,z+4*rad),(z-4*rad,z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (q.1-h*V) (q.2+h*V),∀ y∈Icc (q.1-h*V) (q.2+h*V),
      ∀ l∈Icc lo hi,∀ f∈Icc lo hi,
      (∀ w∈Icc lo hi,shallowForesightAction Hs h x l≤shallowForesightAction Hs h x w) →
      (∀ w∈Icc lo hi,shallowForesightAction Hs h y f≤shallowForesightAction Hs h y w) →
      |(x-l)/h-(y-f)/h|≤K) →
    ∀ Φ χ : ℝ→ℝ,Continuous Φ → ContDiff ℝ 1 χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,|x-z|≤rad → χ x=1) → (∀ x,2*rad< |x-z| → χ x=0) →
    (∀ y,|Φ y|≤Z) → Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    (∫ y,|Φ y-(if y≤0 then 1 else -1)|)≤I → (∫ x,|deriv χ x|)≤J →
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|≤rad/2 := by
  obtain ⟨B,hB,phase⟩ := reverse_joint_actual_wing_phase_from_split
  filter_upwards [eventually_ge_atTop (1:ℝ),reverse_joint_local_phase_powers hk θp htθ hj hB Jn Zn In,
    (tendsto_rpow_atTop (show 0<κ/6000 by positivity)).eventually (eventually_ge_atTop (2:ℝ))] with V V1 powers large
  intro h rad c K φ hφ t z p lo hi ht ab rp U Hs m a k low cap lip room os Φ χ cf cw ck range flat off wave dint iB jB Q
  have vp := zero_lt_one.trans_le V1
  have hp : 0<h := by dsimp only [h]; positivity
  have ap : 0<a := (half_pos (Real.rpow_pos_of_pos vp _)).trans_le low
  have kp : 0<k := Real.rpow_pos_of_pos ap _
  have Kp : 0≤K := Real.rpow_nonneg vp.le _
  have KV : K≤V := by
    calc K ≤ V^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [hk])
         _ = V := Real.rpow_one V
  have cp : 0≤c := by dsimp only [c]; positivity
  have cr : c≤rad := by dsimp only [c,rad]; nlinarith only [mul_le_mul_of_nonneg_left large (mul_nonneg hp.le vp.le)]
  have av : a≤V := by
    apply (le_abs_self a).trans (reverse_joint_actual_two_flank_height φ hφ rp ht (speed:=p) ?_).2
    intro y hy; apply cap y; apply abs_le.mpr
    rcases hy with hl|hr
    · have lo := mul_le_mul_of_nonneg_left hl.1 rp.le; have hi := mul_le_mul_of_nonneg_left hl.2 rp.le
      rw [←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at lo hi
      constructor <;> linarith only [lo,hi,rp]
    · have lo := mul_le_mul_of_nonneg_left hr.1 rp.le; have hi := mul_le_mul_of_nonneg_left hr.2 rp.le
      rw [inv_neg,neg_mul,mul_neg,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at lo hi
      constructor <;> linarith only [lo,hi,rp]
  obtain ⟨slope,edge,profile⟩ := powers a K low le_rfl
  let I₀ := ∫ y,|Φ y-(if y≤0 then 1 else -1)|
  let J₀ := ∫ x,|deriv χ x|
  have i0 : 0≤I₀ := integral_nonneg (fun _ => abs_nonneg _)
  have j0 : 0≤J₀ := integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨gp,high,localize⟩ := reverse_joint_local_phase_margin hp vp ap av Kp KV hB rp kp Zn j0 i0 slope
    (show 16*(8+J₀)*h*V^2≤a*rad by nlinarith only [edge,mul_le_mul_of_nonneg_right jB (mul_nonneg hp.le (sq_nonneg V))])
    (show 8*(5+Z)*I₀*V≤a*k*rad by nlinarith only [profile,mul_le_mul_of_nonneg_right iB (mul_nonneg (show 0≤5+Z by positivity) vp.le)])
  obtain ⟨JU,JUbound⟩ := physicalKSHeightSlope_lipschitz φ hφ ht
  obtain ⟨minim,bound⟩ := phase φ hφ ht hp ab vp kp cp cr rp (show rad≤2*rad by linarith only [rp])
    (show 2*rad≤4*rad by linarith only [rp]) rp cr (show 2*rad≤4*rad by linarith only [rp])
    vp.le Zn Kp Φ χ cf cw ck range flat off wave dint cap lip (fun x _ y _ => JUbound.dist_le_mul x y)
    room os gp (by linarith only [high])
  exact ⟨minim,fun ξ better => localize _ (by have q := (bound ξ better).2; linarith only [q])⟩

end KS.Stability
