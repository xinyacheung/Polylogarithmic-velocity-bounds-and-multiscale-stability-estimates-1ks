import KS.Stability.Flanks.PhaseMargin
import KS.Stability.Flanks.PhaseGeometry
import KS.Stability.Flanks.PhasePlatform
import KS.Stability.DeepWings.ActualFinitePhase
import KS.Stability.Reverse.JointLocalMacroDeepPhase
import KS.Stability.Reverse.JointActualSampleHeight
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- An isolated scheduled mark admits a genuine minimizing phase at
every active interior time, including threshold transitions. Only the
same two short-age finite wings of the fixed representative are used. -/
theorem macro_flank_active_phase {Z J I : ℝ} (zp : 0≤Z) (jp : 0≤J) (ip : 0≤I) :
    ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t z K : ℝ},(j.L:ℝ)=V → 0<j.a → t∈Ioo j.a j.b →
    let h:=j.age
    let rad:=h*V*V^(1/12000:ℝ)
    let o:=j.speed*(t-j.epoch)
    let lab:=z+o
    ∀ rp : 0<rad,1≤h*V → 40*h*V≤rad →
    Icc (z-3*rad) (z+3*rad)⊆Ioo (j.u+4*h*V) (j.v-4*h*V) →
    (∀ y∈Icc j.u j.v,|physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤V) →
    (∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,|physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
       physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) →
    MacroFlankRealWingOscillation j t z V h rad →
    V^(1-1/1000000:ℝ)/32≤physicalTwoFlankHalfJump φ hφ rad rp t lab →
    localizedPhysicalFlankFit φ hφ t lab rad rp Z J I := by
  let C₁:=∫ y,|(schwartzDerivative 1 unitFlankKernel y).re|
  have cpos : 0≤C₁:=integral_nonneg (fun _=>abs_nonneg _)
  filter_upwards [macro_flank_phase_margin zp cpos ip (by linarith : 0≤2+J),eventually_ge_atTop (1:ℝ)] with V margin V1
  intro φ hφ j t z K vel ap ht h rad o lab rp hV wide room cap lip audited large
  let A:=physicalTwoFlankHalfJump φ hφ rad rp t lab
  let m:=physicalTwoFlankCenter φ hφ rad rp t lab
  let k:=A^(1/3:ℝ)
  let U:=physicalKSHeightSlope φ hφ t
  let H:=physicalKSGalileanHeight φ hφ j.speed j.epoch t
  let F:=twoFootEnvelopeIn H h j.u j.v
  let S:=2*V^(1-1/24000:ℝ)
  let D:=2*h*S*(V+V)
  let pL:=deriv F (z-rad)
  let pR:=deriv F (z+rad)
  let SL:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') lab) t
  let SR:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) lab) t
  have mid : m=(SL+SR)/2:=rfl
  have jump : A=(SL-SR)/2:=rfl
  have tp:=ap.trans ht.1
  have hp : 0<h:=j.hAge
  have vp:=zero_lt_one.trans_le V1
  have ap' : 0<A:=(div_pos (Real.rpow_pos_of_pos vp _) (by norm_num : (0:ℝ)<32)).trans_le large
  have kp : 0<k:=Real.rpow_pos_of_pos ap' _
  have cube : k^3=A:=by dsimp only [k];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul ap'.le];norm_num
  have depth0 : 0≤D:=by dsimp only [D,S];positivity
  have buf:=macro_flank_phase_geometry (z:=z) rp hp vp wide
  obtain ⟨anchorL,anchorR,boxL,boxR,kernL,kernR,inL,inR⟩:=buf
  have vfield : 0<j.L:=by exact_mod_cast (show 0<(j.L:ℝ) from vel ▸ vp)
  have pl:=macro_flank_phase_platform (z:=z) (rad:=rad) j ap ht vfield (vel ▸ cap) lip
  simp only [vel] at pl
  obtain ⟨ptsL,sampL⟩:=pl audited (z-5/2*rad,z-2*h*V) (by simp [h]) (boxL.trans room) (z-rad) anchorL
  obtain ⟨ptsR,sampR⟩:=pl audited (z+2*h*V,z+5/2*rad) (by simp [h]) (boxR.trans room) (z+rad) anchorR
  have lmeasure : |SL-j.speed-pL|≤S+D*rad⁻¹*C₁:=by
    simpa only [abs_of_pos rp] using sampL rad rp.ne' kernL
  have rmeasure : |SR-j.speed-pR|≤S+D*rad⁻¹*C₁:=by
    simpa only [abs_neg,abs_of_pos rp] using sampR (-rad) (neg_ne_zero.mpr rp.ne') kernR
  have relative (x : ℝ) (hx : x∈Icc (z-3*rad) (z+3*rad)) : |U (x+o)-j.speed|≤V:=by
    obtain ⟨l,r⟩:=room hx
    apply cap x
    constructor <;> linarith only [l,r,mul_pos hp vp]
  have bounded (x : ℝ) (hx : |x-lab|≤2*rad) : |U x-j.speed|≤V:=by
    have e : x-o-z=x-lab:=by dsimp only [lab];ring
    have ax:=abs_le.mp hx
    have H:=relative (x-o) ⟨by linarith only [ax.1,e,rp],by linarith only [ax.2,e,rp]⟩
    rwa [sub_add_cancel] at H
  have less (x : ℝ) {r : ℝ} (er : |r|=rad) (ck : r⁻¹*(lab-x)∈Icc (1:ℝ) 2) : |x-lab|≤2*rad:=by
    have rn : r≠0:=fun e=>by rw [e,abs_zero] at er;linarith
    have q:=mul_le_mul_of_nonneg_left (show |r⁻¹*(lab-x)|≤2 from (abs_of_nonneg (zero_le_one.trans ck.1)).trans_le ck.2) (abs_nonneg r)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ rn,one_mul,er,abs_sub_comm,mul_comm rad] at q
  have SLcap : |SL-j.speed|≤V:=reverse_joint_actual_sample_height φ hφ rp.ne' tp (fun x hx=>bounded x (less x (abs_of_pos rp) hx))
  have SRcap : |SR-j.speed|≤V:=reverse_joint_actual_sample_height φ hφ (neg_ne_zero.mpr rp.ne') tp
    (fun x hx=>bounded x (less x (by rw [abs_neg,abs_of_pos rp]) hx))
  have amax : A≤V:=by linarith only [jump,(abs_le.mp SLcap).2,(abs_le.mp SRcap).1]
  have mcap : |m-j.speed|≤V:=abs_le.mpr ⟨by linarith only [mid,(abs_le.mp SLcap).1,(abs_le.mp SRcap).1],
    by linarith only [mid,(abs_le.mp SLcap).2,(abs_le.mp SRcap).2]⟩
  obtain ⟨sg,price⟩:=margin hp hV kp cube amax large
  change 2*S+D*rad⁻¹*C₁≤A/2 at sg
  intro Φ χ cf cw ck range flat off wave dint step χJ Q
  have Ucap (x : ℝ) (nx : χ x≠0) : |U x-m|≤2*V:=by
    have ax:=bounded x (le_of_not_gt (fun h=>nx (off x h)))
    have tr:=abs_sub_le (U x) j.speed m
    rw [abs_sub_comm j.speed m] at tr;linarith only [tr,ax,mcap]
  have nroom : Icc (z-2*rad) (z+2*rad)⊆Ioo (j.u+4*h*(j.L:ℝ)) (j.v-4*h*(j.L:ℝ)):=by
    rw [vel];exact (Icc_subset_Icc (by linarith only [rp]) (by linarith only [rp])).trans room
  have win:=j.wing_actual_finite_phase (a:=A) (k:=k) (m:=m) (z:=z) (c:=16*h*V) (W:=rad/2) (R:=2*rad)
    (g:=A/2) (M:=2*V) (D:=D) ap ht vfield nroom lip ap' kp (by positivity)
    (by linarith only [wide,mul_pos hp vp]) (by positivity) (by linarith only [rp]) (by positivity) (by positivity) depth0 zp
    Φ χ cf cw ck range wave
    (fun x hx=>flat x (hx.trans (by linarith only [rp]))) off dint Ucap (by
      intro y lo hi
      by_cases h : y≤z
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at lo hi
        exact (ptsL y (inL y ⟨by linarith only [hi],by linarith only [lo]⟩)).2
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at lo hi
        exact (ptsR y (inR y ⟨by linarith only [lo],by linarith only [hi]⟩)).2) (by
      intro y hy _
      have d:=(ptsR y (inR y hy)).1
      change |deriv F y-pR|≤S at d
      change A/2≤m-j.speed-deriv F y
      linarith only [sg,(abs_le.mp d).2,(abs_le.mp rmeasure).1,mid,jump]) (by
      intro y hy _
      have d:=(ptsL y (inL y hy)).1
      change |deriv F y-pL|≤S at d
      change A/2≤deriv F y-(m-j.speed)
      linarith only [sg,(abs_le.mp d).1,(abs_le.mp lmeasure).2,mid,jump]) (by
      have c0 : 0≤A*(2*(2*V)+A*(Z+1))*k⁻¹:=by positivity
      have C:=mul_le_mul_of_nonneg_left step c0
      change 2*(A*(4*V+A*(Z+1))*k⁻¹*I)<4*A*((A/2)*(rad/2)-((2*V+A/2)*(16*h*V)+D*(2+J))) at price
      have vat' : D*(2+(∫ x,|deriv χ x|))≤D*(2+J):=mul_le_mul_of_nonneg_left (by linarith only [χJ]) depth0
      have gain:=mul_le_mul_of_nonneg_left vat' (show 0≤4*A by positivity)
      linarith only [C,price,gain]
      )
  exact ⟨win.1,fun ξ hx=>(win.2 ξ hx).1.le⟩
end KS.Stability
