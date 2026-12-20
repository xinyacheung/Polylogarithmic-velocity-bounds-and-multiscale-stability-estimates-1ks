import KS.Stability.Reverse.JointLocalPhysicalIsolatedSidesOn
import KS.Stability.Reverse.JointLocalLabSidesSpread
import KS.Stability.Reverse.JointLocalGalileanMeasuredJump
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At every isolated central mark of the same true finite parent grid,
the measured physical half-jump retains the actual central foot jump.
All source and sample constants precede the solution and epoch. -/
theorem reverse_joint_local_physical_mark_sample_on {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ B N C : ℝ,1≤B ∧ 1≤N ∧ 0≤C ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s T a b L R o step : ℝ),
      0<T → 0<step → 0<s-h-4*r^4 → L≤R →
      a+(5*h+T)*M<L-M*T → R+M*T<b-(5*h+T)*M →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      let δ := h*ρ
      let travel := (h+8*T)*ρ
      ∀ Z : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
          (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z i t-Z i u|≤M*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i)) →
        ∀ i₀ : ℤ,o+i₀*step∈Icc L R → ∀ c D : ℝ,
        let z := Z i₀ T
        let shift := p*(s+T-epoch)
        let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
        c≤D → h*M+δ+travel<c →
        L≤z-D-h*M-δ-M*T → z+D+h*M+δ+M*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → Z i T=z ∨ D+h*M+δ+travel< |Z i T-z|) →
        ∀ rad : ℝ,∀ rp : 0<rad,c≤rad → 2*rad≤D →
        ∀ v∈Icc (a+shift) (b+shift),∀ w∈Icc (a+shift) (b+shift),
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h (z+shift) v≤shallowForesightAction G h (z+shift) f) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h (z+shift) w≤shallowForesightAction G h (z+shift) f) →
        let K := max (step/T) ((D+2*h*M)/(h+T))+6*ρ
        let err := N*V^(2-κ/500)*T
        let d := Real.sqrt (err*h)
        let fee := (c+h*M)/(h+T)+4*err/d+2*d/h
        ((z+shift-v)/h-(z+shift-w)/h)/2-fee-(K+M*h*K*(C/rad))≤
          physicalTwoFlankHalfJump φ hφ rad rp (s+T) (z+shift) := by
  obtain ⟨B,hB,grid⟩ := reverse_joint_local_physical_isolated_sides_on hk h1 hj
  obtain ⟨N,hN,source⟩ := reverse_joint_local_physical_long_short hk h1 hj
  obtain ⟨C,hC,measure⟩ := reverse_joint_local_galilean_measured_jump
  refine ⟨B,N,C,hB,hN,hC,?_⟩
  filter_upwards [grid,source,reverse_joint_local_short_foot_powers hk h1 hj] with V gridV sourceV power
  intro r h M φ hφ p epoch s T a b L R o step Tp sp past LR low high cap H ρ δ travel
    Z original
  have sides := gridV φ hφ p epoch s T a b L R o step Tp sp past LR low high cap Z original
  intro i hi c D z shift G cD gap lroom rroom iso rad rp cr rD v vI w wI vm wm K err d fee
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mp : 0<M := me ▸ vp
  have rpos : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rpos.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have st : 0<s+T := by linarith only [start,pow_nonneg rpos.le 4,Tp]
  have mt := mul_nonneg mp.le Tp.le
  have hm := mul_nonneg hp.le mp.le
  have rr : 0≤ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have dn : 0≤δ := mul_nonneg hp.le rr
  have tr : 0≤travel := mul_nonneg (by positivity) rr
  have dist : h*M<c := by linarith only [gap,dn,tr]
  have cp := hm.trans dist.le
  have er : 0<err := mul_pos (mul_pos (zero_lt_one.trans_le hN) (Real.rpow_pos_of_pos vp _)) Tp
  have dpos : 0<d := Real.sqrt_pos.mpr (mul_pos er hp)
  have kp : 0≤K := add_nonneg ((div_nonneg sp.le Tp.le).trans (le_max_left ..)) (mul_nonneg (by norm_num) rr)
  have ab : a≤b := by nlinarith only [low,high,LR,mt,hm]
  have room : Icc (z-D) (z+D)⊆Ioo (a+4*h*M) (b-4*h*M) := by
    intro x hx; constructor <;> nlinarith only [hx.1,hx.2,lroom,rroom,low,high,mt,hm,dn]
  obtain ⟨_,lip⟩ := reverse_joint_local_parent_height φ hφ p epoch rpos small start
    (fun t ht z hz => cap t ⟨by linarith only [ht.1,hp],ht.2⟩ z hz)
  have birth := lip 0 ⟨le_rfl,Tp.le⟩
  simp only [add_zero] at birth
  have side := reverse_joint_local_lab_sides_spread G cp (add_pos hp Tp).le (sides i hi c D cD gap lroom rroom iso)
  apply measure φ hφ st ab hp Tp mp dpos er.le kp dist rp cr rD birth (lip T ⟨Tp.le,le_rfl⟩) room ?_ vI wI vm wm side
  intro x hx
  have inside : x∈Ioo (a+(5*h+T)*M) (b-(5*h+T)*M) := by
    constructor <;> nlinarith only [hx.1,hx.2,lroom,rroom,low,high,mt,dn,cD]
  exact sourceV φ hφ p epoch s T a b x Tp past inside cap

end KS.Stability


