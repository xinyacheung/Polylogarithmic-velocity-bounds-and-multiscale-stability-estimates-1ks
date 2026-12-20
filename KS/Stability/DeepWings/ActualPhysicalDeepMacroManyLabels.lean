import KS.Stability.Reverse.JointLocalPhysicalMaturity
import KS.Stability.Reverse.JointLocalCaptureMacroPowers
import KS.Stability.DeepWings.ActualMaturityMultiplicity
open Set Filter MeasureTheory SchwartzMap
set_option maxHeartbeats 900000
namespace KS.Stability

/-- Each physical deep deficit at the observation time belongs to a
mature true shock label containing a power of the amplitude many preselected grid marks. -/
theorem actual_deep_wing_physical_deep_macro_many_labels {κ θ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (θ0 : 0≤θ) (ht : θ<κ/12000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let step := T₀*V^(1-κ/6000)
    let D := h*V^(2-θ)
    let reach := D/(8*V)
    64≤V^(κ/6000-θ) →
    ∀ T∈Icc T₀ (2*T₀),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s a b L R o x : ℝ),0<s-h-4*r^4 →
      a+(5*h+T)*V<L-V*T → R+V*T<b-(5*h+T)*V →
      L≤x-2*h*V-V*T → x+2*h*V+V*T≤R →
      let H := fun τ => physicalKSGalileanHeight φ hφ p epoch (s+τ)
      (∀ u∈Icc (s-h-4*r^4) (s+T),∀ y∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch u y|≤V) →
      D≤H T x-twoFootEnvelopeIn (H T) h a b x →
      ∀ (I : Finset ℤ) (Y : ℤ→ℝ→ℝ),
      (∀ i : ℤ,o+i*step∈Icc L R → i∈I) →
      (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 T ∧
        (∀ τ∈Icc 0 T,∀ u∈Icc 0 T,|Y i τ-Y i u|≤V*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h T (Y i)) →
      ∃ i : ℤ,o+i*step∈Icc L R ∧ |Y i T-x|≤h*V ∧
        (∃ l∈Icc a b,∃ f∈Icc a b,l<x-reach ∧ x+reach<f ∧
          (∀ y∈Icc a b,shallowForesightAction (H T) h (Y i T) l≤shallowForesightAction (H T) h (Y i T) y) ∧
          ∀ y∈Icc a b,shallowForesightAction (H T) h (Y i T) f≤shallowForesightAction (H T) h (Y i T) y) ∧
        V^(κ/6000-θ)/32≤((I.filter (fun k => Y k T=Y i T)).card:ℝ) := by
  obtain ⟨C,B,N,hC,hB,hN,mature⟩ := reverse_joint_local_physical_maturity hk h1 hj
  filter_upwards [mature,reverse_joint_local_short_foot_powers hk h1 hj,
    reverse_joint_local_capture_macro_powers hk θ0 ht hC (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hN)] with V paid power scales
  intro r h T₀ step D reach ampl T hT φ hφ p epoch s a b L R o x past low high left right H cap deep I Y lattice marks
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mEq : ((V^(-(1/3:ℝ)))^3)⁻¹=V := me
  have hEq : (V^(-(1/3:ℝ)))^4*V^j=h := rfl
  change ∀ φ hφ p epoch s S t T a b L R o step x D, _ at paid
  simp only [mEq,hEq] at paid
  let τ := h*V^(-θ)/(16*C)
  let t := T-τ
  let A := reach/h
  let k := Real.sqrt (N*V^(2-κ/500)/h)
  let ρ := k*Real.sqrt t
  let δ := h*ρ
  let travel := (h+8*t)*ρ
  have Tp₀ : 0<T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have Tp := Tp₀.trans_le hT.1
  have Dp : 0<D := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have sp : 0<step := mul_pos Tp₀ (Real.rpow_pos_of_pos vp _)
  have hv := mul_pos hp vp
  have vT := mul_pos vp Tp
  have LR : L≤R := by linarith only [left,right,hv,vT]
  obtain ⟨tpos,tT,duration,mid,noise,short,clock,space⟩ := scales h hp T hT
  change 0<t at tpos
  change t≤T at tT
  change step<t*A at space
  change δ+travel<h*A/4 at short
  have reachP : reach≤h*V/8 := by
    have e : V^(2-θ)≤V^2 := by rw [←Real.rpow_natCast V 2]; apply Real.rpow_le_rpow_of_exponent_le V1; norm_num; linarith only [θ0]
    dsimp only [reach,D]; apply (div_le_iff₀ (show 0<8*V by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left e hp.le]
  have ha : h*A=reach := by dsimp only [A]; field_simp
  have travelp : 0≤travel := mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have small : δ≤h*V := by linarith only [short,travelp,reachP,ha,hv]
  have mt := mul_le_mul_of_nonneg_left tT vp.le
  have base₀ : h≤T₀ := by
    have m := Real.one_le_rpow V1 (show 0≤κ/3000 by positivity)
    dsimp only [T₀]; nlinarith only [mul_le_mul_of_nonneg_left m hp.le]
  have tbase := base₀.trans hT.1
  have rtime := mul_le_mul_of_nonneg_left tbase vp.le
  have room : Icc (x-reach) (x+reach)⊆Ioo (a+7*h*V) (b-7*h*V) := by
    intro q hq; constructor <;> nlinarith only [low,high,left,right,reachP,hq.1,hq.2,hv,vT,rtime]
  obtain ⟨z,znear,feet,α,ia,β,ib,wide,all⟩ := paid φ hφ p epoch s T t T a b L R o step x D
    tpos tT le_rfl Dp LR past low high cap room duration deep mid noise
    (by change L≤x-h*V-δ-V*t; linarith only [left,small,mt])
    (by change x+h*V+δ+V*t≤R; linarith only [right,small,mt]) short clock Y marks
  have fit : step<β-α := space.trans_le wide
  let n : ℤ := ⌊(α-o)/step⌋+1
  have cast : (n:ℝ)=(⌊(α-o)/step⌋:ℝ)+1 := by simp [n]
  have one := Int.lt_floor_add_one ((α-o)/step)
  have two := Int.floor_le ((α-o)/step)
  have eq := div_mul_cancel₀ (α-o) sp.ne'
  have inside : o+n*step∈Ioo α β := by rw [cast]; constructor <;>
      nlinarith only [fit,eq,mul_lt_mul_of_pos_right one sp,mul_le_mul_of_nonneg_right two sp.le]
  have active : o+n*step∈Icc L R := ⟨ia.1.trans inside.1.le,inside.2.le.trans ib.2⟩
  refine ⟨n,active,?_,?_,?_⟩
  · rw [all n inside]; exact znear
  · rw [all n inside]; exact feet
  · rw [all n inside]
    have τsmall : τ≤h/16 := by
      have pow := Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr θ0)
      dsimp only [τ]
      apply (div_le_iff₀ (show 0<16*C by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left pow hp.le,mul_le_mul_of_nonneg_left hC hp.le]
    have tlarge : T₀/2≤t := by
      dsimp only [t]
      linarith only [τsmall,base₀,hT.1,hp]
    have sizeA : V^(1-θ)/8≤A := by
      dsimp only [A,reach,D]
      rw [show (2-θ:ℝ)=(1-θ)+1 by ring,Real.rpow_add vp,Real.rpow_one]
      field_simp [hp.ne',vp.ne']
      exact le_rfl
    exact actual_deep_wing_native_fiber_card V1 Tp₀ tlarge sizeA rfl ampl I Y lattice
      ⟨α,ia,β,ib,wide,all⟩

end KS.Stability
