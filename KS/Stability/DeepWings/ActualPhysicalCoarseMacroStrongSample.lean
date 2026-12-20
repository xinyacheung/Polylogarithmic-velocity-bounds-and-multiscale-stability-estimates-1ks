import KS.Stability.Reverse.JointLocalPhysicalMarkSampleOn
import KS.Stability.DeepWings.ActualCoarseMeasuredMarginMacro
import KS.Stability.DeepWings.ActualCoarseTrajectory
open Set Filter MeasureTheory SchwartzMap
set_option maxHeartbeats 1400000
namespace KS.Stability

/-- On one true protected parent, a strong isolated central foot pair
forces a physical sample of the same power on the original fine grid
restricted to the fixed coarse labels.
No amplitude lower bound on measured samples is assumed. -/
theorem actual_deep_wing_physical_coarse_macro_strong_sample {κ θ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (ht : θ<κ/12000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let rad := h*V*V^(κ/6000)
    let step := T₀*V^(1-κ/6000)
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(κ/12000) → ∀ T∈Icc T₀ (2*T₀),
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s a b L R o : ℝ),
      0<s-h-4*r^4 → L≤R →
      a+(5*h+T)*V<L-V*T → R+V*T<b-(5*h+T)*V →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤V) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      ∀ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 T ∧
          (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Y i t-Y i u|≤V*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Y i)) →
        ∀ i₀ : ℤ,o+i₀*step∈Icc L R → i₀%(m:ℤ)=0 →
        let z := Y i₀ T
        let shift := p*(s+T-epoch)
        let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
        L≤z-4*rad-2*h*V-V*T → z+4*rad+2*h*V+V*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → i%(m:ℤ)=0 → Y i T=z ∨ 4*rad+2*h*V< |Y i T-z|) →
        ∀ v∈Icc (a+shift) (b+shift),∀ w∈Icc (a+shift) (b+shift),
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h (z+shift) v≤shallowForesightAction G h (z+shift) f) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h (z+shift) w≤shallowForesightAction G h (z+shift) f) →
        V^(1-θ)/8≤((z+shift-v)/h-(z+shift-w)/h)/2 →
        ∀ rp : 0<rad,V^(1-θ)/16≤physicalTwoFlankHalfJump φ hφ rad rp (s+T) (z+shift) := by
  obtain ⟨B,N,C,hB,hN,hC,source⟩ := reverse_joint_local_physical_mark_sample_on hk h1 hj
  have Bp := zero_lt_one.trans_le hB
  have Np := zero_lt_one.trans_le hN
  have u : 0<κ/6000 := by positivity
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj,
    actual_deep_wing_coarse_measured_margin_macro (A:=4) hk ht (by norm_num) Bp Np hC,
    (tendsto_rpow_atTop u).eventually (eventually_ge_atTop (2:ℝ))] with V paid power loss large
  intro r h T₀ rad step m mp msmall T age φ hφ p epoch s a b L R o past LR low high cap H Y actual i0 hi0 mult z shift G left right iso v vI w wI vm wm jump rp
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change ((r^3)⁻¹:ℝ)=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have Tp₀ : 0<T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have Tp : 0<T := Tp₀.trans_le age.1
  have sp : 0<step := mul_pos Tp₀ (Real.rpow_pos_of_pos vp _)
  have radp : 0<rad := mul_pos (mul_pos hp vp) (Real.rpow_pos_of_pos vp _)
  have cr : 2*h*V≤rad := by dsimp only [rad]; nlinarith only [mul_le_mul_of_nonneg_left large (mul_nonneg hp.le vp.le)]
  change ∀ φ hφ p epoch s T a b L R o step, _ at paid
  have mEq : ((V^(-(1/3:ℝ)))^3)⁻¹=V := me
  have hEq : (V^(-(1/3:ℝ)))^4*V^j=h := rfl
  simp only [mEq,hEq] at paid
  let co := (m:ℝ)*step
  have cop : 0<co := mul_pos (by exact_mod_cast mp) sp
  let Z := fun (i : ℤ) => Y (i*(m:ℤ))
  have lattice_eq (i : ℤ) : o+((i*(m:ℤ):ℤ):ℝ)*step=o+(i:ℝ)*co := by
    dsimp only [co]
    push_cast
    ring
  have grid (i : ℤ) (hi : o+(i:ℝ)*co∈Icc L R) :
      Z i 0=o+(i:ℝ)*co ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
        (∀ τ∈Icc 0 T,∀ q∈Icc 0 T, |Z i τ-Z i q|≤V*|τ-q|) ∧
        actualFiniteMarkerVelocity H a b h T (Z i) := by
    have q := actual (i*(m:ℤ)) ((lattice_eq i).symm ▸ hi)
    exact ⟨q.1.trans (lattice_eq i),q.2⟩
  obtain ⟨j,ijeq,jroom⟩ := actual_deep_wing_coarse_lattice_labels m mp i0 mult hi0
  have same : Z j T=z := congrArg (fun i : ℤ => Y i T) ijeq.symm
  have isoZ (k : ℤ) (hk : o+(k:ℝ)*co∈Icc L R) :
      Z k T=z ∨ 4*rad+2*h*V< |Z k T-z| :=
    iso (k*(m:ℤ)) ((lattice_eq k).symm ▸ hk) (Int.mul_emod_left _ _)
  have isoAtCoarse := paid φ hφ p epoch s T a b L R o co Tp cop past LR low high cap Z grid j jroom
  let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
  have budget := loss h hp m (by positivity) msmall T age
  have bound : h*ρ+(h+8*T)*ρ≤h*V/2 := budget.1
  have hpv := mul_pos hp vp
  have rr : 0≤(h+8*T)*ρ := mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have gap : h*V+h*ρ+(h+8*T)*ρ<2*h*V := by linarith only [bound,hpv]
  have leftB : L≤z-4*rad-h*V-h*ρ-V*T := by linarith only [left,bound,hpv,rr]
  have rightB : z+4*rad+h*V+h*ρ+V*T≤R := by linarith only [right,bound,hpv,rr]
  have sides := isoAtCoarse (2*h*V) (4*rad) (by linarith only [cr,radp]) gap
    (by simpa only [same] using leftB) (by simpa only [same] using rightB) (by
      intro i hi
      rcases isoZ i hi with co|far
      · exact Or.inl (co.trans same.symm)
      · apply Or.inr
        change 4*rad+h*V+h*ρ+(h+8*T)*ρ< |Z i T-Z j T|
        rw [same]
        linarith only [far,bound,hpv]) rad rp cr (by linarith only [radp]) v vI w wI
    (by simpa only [same] using vm) (by simpa only [same] using wm)
  have price := budget.2.2
  have radius : 4*h*V*V^(κ/6000)=4*rad := by dsimp only [rad]; ring
  rw [same] at sides
  rw [radius] at price
  let K := max (co/T) ((4*rad+2*h*V)/(h+T))+6*ρ
  let err := N*V^(2-κ/500)*T
  let d := Real.sqrt (err*h)
  let f := (2*h*V+h*V)/(h+T)+4*err/d+2*d/h
  change f+(K+V*h*K*(C/rad))≤V^(1-θ)/16 at price
  change ((z+shift-v)/h-(z+shift-w)/h)/2-f-(K+V*h*K*(C/rad))≤physicalTwoFlankHalfJump φ hφ rad rp (s+T) (z+shift) at sides
  linarith only [price,sides,jump]


end KS.Stability

