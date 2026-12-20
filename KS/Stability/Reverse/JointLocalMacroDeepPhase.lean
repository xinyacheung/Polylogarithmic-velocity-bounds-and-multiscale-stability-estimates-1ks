import KS.Stability.Reverse.JointLocalMacroDeepDichotomy
import KS.Stability.Reverse.JointLocalPhysicalMacroPhaseInputs
import KS.Stability.Reverse.JointLocalMacroPhaseSnapshot
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured physical shock at all allowed normalized shapes and
cutoffs has a true minimum in the middle half sampling radius. -/
def localizedPhysicalFlankFit (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (t z rad : ℝ) (rp : 0<rad) (Z J I : ℝ) : Prop :=
  let U := physicalKSHeightSlope φ hφ t
  let m := physicalTwoFlankCenter φ hφ rad rp t z
  let a := physicalTwoFlankHalfJump φ hφ rad rp t z
  let k := a^(1/3:ℝ)
  ∀ Φ χ : ℝ→ℝ,Continuous Φ → ContDiff ℝ 1 χ → HasCompactSupport χ →
  (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,|x-z|≤rad → χ x=1) → (∀ x,2*rad< |x-z| → χ x=0) →
  (∀ y,|Φ y|≤Z) → Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
  (∫ y,|Φ y-(if y≤0 then 1 else -1)|)≤I → (∫ x,|deriv χ x|)≤J →
  let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
  (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|≤rad/2

/-- Physical depth at any point in a fixed macro-window yields either a
distinct nearby marked observer or a genuinely sampled local fitted phase.
The entire proof uses a single finite parent and the same paths at all times. -/
theorem reverse_joint_local_macro_deep_phase {κ θ j Z J I : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (θp : 0<θ) (ht : 2*θ<κ/12000) (Zn : 0≤Z) (Jn : 0≤J) (In : 0≤I) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let S := 2*T₀
    let rad := h*V*V^(κ/6000)
    let step := T₀*V^(1-κ/6000)
    let D := h*V^(2-θ)
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s a b L R o : ℝ),0<s-h-4*r^4 → L≤R →
      a+(5*h+S)*V<L-V*S → R+V*S<b-(5*h+S)*V →
      let H := fun τ => physicalKSGalileanHeight φ hφ p epoch (s+τ)
      (∀ u∈Icc (s-h-4*r^4) (s+S),∀ y∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch u y|≤V) →
      ∃ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
          (∀ τ∈Icc 0 S,∀ u∈Icc 0 S,|Y i τ-Y i u|≤V*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h S (Y i)) ∧
        ∀ T∈Icc T₀ S,∀ x,L≤x-4*rad-3*h*V-V*T → x+4*rad+3*h*V+V*T≤R →
          D≤H T x-twoFootEnvelopeIn (H T) h a b x →
          ∃ i : ℤ,o+i*step∈Icc L R ∧ |Y i T-x|≤h*V ∧
            (∃ α∈Icc L R,∃ β∈Icc L R,step<β-α ∧ ∀ k : ℤ,o+k*step∈Ioo α β → Y k T=Y i T) ∧
            ((∃ k : ℤ,o+k*step∈Icc L R ∧ Y k T≠Y i T ∧ |Y k T-Y i T|≤4*rad+2*h*V) ∨
              ∀ rp : 0<rad,
                let z := Y i T+p*(s+T-epoch)
                let a := physicalTwoFlankHalfJump φ hφ rad rp (s+T) z
                V^(1-2*θ)/2≤a ∧ localizedPhysicalFlankFit φ hφ (s+T) z rad rp Z J I) := by
  filter_upwards [reverse_joint_local_macro_deep_dichotomy hk h1 hj θp ht,
    reverse_joint_local_physical_macro_phase_inputs hk h1 hj ht,
    reverse_joint_local_macro_phase_snapshot hk θp.le ht hj Zn Jn In,
    eventually_ge_atTop (1:ℝ)] with V source params phase V1
  intro r h T₀ S rad step D φ hφ p epoch s a b L R o past LR low high H cap
  obtain ⟨Y,grid,branch⟩ := source φ hφ p epoch s a b L R o past LR low high cap
  refine ⟨Y,grid,?_⟩
  intro T hT x xl xr depth
  obtain ⟨i,hi,near,wide,decision⟩ := branch T hT x xl xr depth
  refine ⟨i,hi,near,wide,?_⟩
  rcases decision with has|sample
  · exact Or.inl has
  by_cases other : ∃ k : ℤ,o+k*step∈Icc L R ∧ Y k T≠Y i T ∧ |Y k T-Y i T|≤4*rad+2*h*V
  · exact Or.inl other
  apply Or.inr
  let z := Y i T
  let shift := p*(s+T-epoch)
  change |z-x|≤h*V at near
  have vp := zero_lt_one.trans_le V1
  have hp : 0<h := by dsimp only [h,r]; positivity
  have tp : 0<T := (mul_pos hp (Real.rpow_pos_of_pos vp (κ/3000))).trans_le hT.1
  have st : 0<s+T := by linarith only [past,hp,pow_nonneg (Real.rpow_nonneg vp.le (-(1/3:ℝ))) 4,tp]
  have sub := mul_le_mul_of_nonneg_right hT.2 vp.le
  have lT : a+(5*h+T)*V<L-V*T := by nlinarith only [low,sub]
  have rT : R+V*T<b-(5*h+T)*V := by nlinarith only [high,sub]
  have capT (u : ℝ) (hu : u∈Icc (s-h-4*r^4) (s+T)) := cap u ⟨hu.1,by linarith only [hu.2,hT.2]⟩
  have incl : Icc 0 T⊆Icc 0 S := Icc_subset_Icc le_rfl hT.2
  have gs := params T hT φ hφ p epoch s a b L R o past LR lT rT capT Y (by
    intro k hk
    obtain ⟨a,ac,disp,vel⟩ := grid k hk
    refine ⟨a,?_,fun u hu v hv => disp u (incl hu) v (incl hv),?_⟩
    · apply ac.mono; rwa [uIcc_of_le tp.le,uIcc_of_le (tp.le.trans hT.2)]
    · filter_upwards [vel] with u hu inside; exact hu (incl inside)) i hi
    (by change L≤z-4*rad-2*h*V-V*T; linarith only [xl,(abs_le.mp near).1])
    (by change z+4*rad+2*h*V+V*T≤R; linarith only [xr,(abs_le.mp near).2]) (by
      intro k hk
      by_cases co : Y k T=z
      · exact Or.inl co
      · exact Or.inr (lt_of_not_ge (fun d => other ⟨k,hk,co,d⟩)))
  have ab : a+shift≤b+shift := by nlinarith only [LR,lT,rT,mul_nonneg vp.le tp.le,mul_nonneg hp.le vp.le]
  intro rp zlab amp
  exact ⟨sample rp,phase φ hφ (s+T) zlab p (a+shift) (b+shift) st ab rp (sample rp) gs.1 gs.2.1 gs.2.2.1 gs.2.2.2⟩

end KS.Stability
