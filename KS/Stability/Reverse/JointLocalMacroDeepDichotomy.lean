import KS.Stability.Reverse.JointLocalPhysicalDeepMacroMark
import KS.Stability.Reverse.JointLocalPhysicalStrongMacroSample
import KS.Stability.Reverse.JointLocalPhysicalMacroGrid
import KS.Stability.Reverse.JointLocalLabMinimizer
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Single fixed parent and fixed grid for every time in the observation
macro-window. A genuine deep point either has a distinct nearby marked
trajectory, or yields a strong measured physical two-flank amplitude. -/
theorem reverse_joint_local_macro_deep_dichotomy {κ θ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (θp : 0<θ) (ht : 2*θ<κ/12000) :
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
              ∀ rp : 0<rad,V^(1-2*θ)/2≤physicalTwoFlankHalfJump φ hφ rad rp (s+T) (Y i T+p*(s+T-epoch))) := by
  have θs : θ<κ/12000 := by linarith only [ht,θp]
  filter_upwards [reverse_joint_local_short_foot_powers hk h1 hj,
    reverse_joint_local_physical_deep_macro_mark hk h1 hj θp.le θs,
    reverse_joint_local_physical_strong_macro_sample hk h1 hj ht,
    (tendsto_rpow_atTop θp).eventually (eventually_ge_atTop (8:ℝ))] with V power deep sample big
  intro r h T₀ S rad step D φ hφ p epoch s a b L R o past LR low high H cap
  let reach := D/(8*V)
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change ((r^3)⁻¹:ℝ)=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have Tp : 0<T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have Sp : 0<S := mul_pos (by norm_num) Tp
  have hpv := mul_pos hp vp
  have radp : 0<rad := mul_pos hpv (Real.rpow_pos_of_pos vp _)
  have vS := mul_nonneg vp.le Sp.le
  have hS : 0≤(5*h+S)*V := mul_nonneg (by positivity) vp.le
  have ab : a≤b := by linarith only [LR,low,high,vS,hS]
  have belt : Icc (L-V*S) (R+V*S)⊆Icc a b := by apply Icc_subset_Icc <;> linarith only [low,high,hS]
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have raw := reverse_joint_local_physical_macro_grid φ hφ p epoch s a b L R o step rp small hp Sp ab start
  dsimp only at raw
  rw [me] at raw
  obtain ⟨Y,grid⟩ := raw (fun u hu => cap u ⟨by linarith only [hu.1,hp],hu.2⟩) belt
  refine ⟨Y,grid S ⟨Sp,le_rfl⟩,?_⟩
  intro T hT x xl xr depth
  have tpos := Tp.trans_le hT.1
  have sub := mul_le_mul_of_nonneg_right hT.2 vp.le
  have lT : a+(5*h+T)*V<L-V*T := by nlinarith only [low,sub]
  have rT : R+V*T<b-(5*h+T)*V := by nlinarith only [high,sub]
  have capT (u : ℝ) (hu : u∈Icc (s-h-4*r^4) (s+T)) := cap u ⟨hu.1,by linarith only [hu.2,hT.2]⟩
  obtain ⟨i,hi,near,⟨l,hl,f,hf,lx,xf,lm,fm⟩,fiber⟩ := deep T hT φ hφ p epoch s a b L R o x past lT rT
    (by change L≤x-2*h*V-V*T; linarith only [xl,radp,hpv])
    (by change x+2*h*V+V*T≤R; linarith only [xr,radp,hpv]) capT depth Y (grid T ⟨tpos,hT.2⟩)
  refine ⟨i,hi,near,fiber,?_⟩
  by_cases other : ∃ k : ℤ,o+k*step∈Icc L R ∧ Y k T≠Y i T ∧ |Y k T-Y i T|≤4*rad+2*h*V
  · exact Or.inl other
  apply Or.inr
  let z := Y i T
  let shift := p*(s+T-epoch)
  change |z-x|≤h*V at near
  change l<x-reach at lx
  change x+reach<f at xf
  have iso (k : ℤ) (hk : o+k*step∈Icc L R) : Y k T=z ∨ 4*rad+2*h*V< |Y k T-z| := by
    by_cases c : Y k T=z
    · exact Or.inl c
    · exact Or.inr (lt_of_not_ge (fun d => other ⟨k,hk,c,d⟩))
  have ltop := reverse_joint_local_lab_minimizer φ hφ p epoch (s+T) a b h z l hl lm
  have ftop := reverse_joint_local_lab_minimizer φ hφ p epoch (s+T) a b h z f hf fm
  have A : reach/h=V^(1-θ)/8 := by
    have eq : V^(2-θ)=V^(1-θ)*V := by rw [show 2-θ=1-θ+1 by ring,Real.rpow_add vp,Real.rpow_one]
    dsimp only [reach,D]; rw [eq]; field_simp
  have strong : V^(1-2*θ)≤reach/h := by
    have room := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le (1-2*θ))
    rw [←Real.rpow_add vp,show θ+(1-2*θ)=1-θ by ring] at room
    rw [A]; linarith only [room]
  have jump : V^(1-2*θ)≤((z+shift-(l+shift))/h-(z+shift-(f+shift))/h)/2 := by
    apply strong.trans
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]; field_simp [hp.ne']; linarith only [lx,xf]
  exact sample T hT φ hφ p epoch s a b L R o past LR lT rT capT Y (grid T ⟨tpos,hT.2⟩) i hi
    (by change L≤z-4*rad-2*h*V-V*T; linarith only [xl,(abs_le.mp near).1])
    (by change z+4*rad+2*h*V+V*T≤R; linarith only [xr,(abs_le.mp near).2]) iso
    _ ltop.1 _ ftop.1 ltop.2 ftop.2 jump

end KS.Stability
