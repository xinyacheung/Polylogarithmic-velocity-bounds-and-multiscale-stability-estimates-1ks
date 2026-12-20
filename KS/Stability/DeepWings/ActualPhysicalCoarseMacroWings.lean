import KS.Stability.Reverse.JointLocalPhysicalIsolatedSidesOn
import KS.Stability.DeepWings.ActualCoarseMeasuredMarginMacro
import KS.Stability.DeepWings.ActualCoarseTrajectory

open Set Filter MeasureTheory SchwartzMap
set_option maxHeartbeats 1400000
namespace KS.Stability

/-- Both protected wings of every isolated coarse mark have true
finite-foot oscillation bounds. Unlike the large-sample statement,
no lower bound for the central jump is required. -/
theorem actual_deep_wing_physical_coarse_macro_wings {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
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
        ∀ q∈({(z+2*h*V,z+4*rad),(z-4*rad,z-2*h*V)} : Set (ℝ×ℝ)),
        ∀ x∈Icc (q.1-h*V+shift) (q.2+h*V+shift),
        ∀ y∈Icc (q.1-h*V+shift) (q.2+h*V+shift),
        ∀ v w : ℝ,v∈Icc (a+shift) (b+shift) → w∈Icc (a+shift) (b+shift) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h x v≤shallowForesightAction G h x f) →
        (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h y w≤shallowForesightAction G h y f) →
        |(x-v)/h-(y-w)/h|≤2*V^(1-κ/12000) := by
  obtain ⟨B,hB,source⟩ := reverse_joint_local_physical_isolated_sides_on hk h1 hj
  have Bp := zero_lt_one.trans_le hB
  have u : 0<κ/6000 := by positivity
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj,
    actual_deep_wing_coarse_measured_margin_macro (A:=4) (θ:=0) hk (by positivity)
      (by norm_num) Bp (show (0:ℝ)<1 by norm_num) (le_refl (0:ℝ)),
    (tendsto_rpow_atTop u).eventually (eventually_ge_atTop (2:ℝ))] with V paid power loss large
  intro r h T₀ rad step m mp msmall T age φ hφ p epoch s a b L R o past LR low high cap H Y actual i0 hi0 mult z shift G left right iso q hq x hx y hy v w hv hw vm wm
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
  have iso' (i : ℤ) (hi : o+(i:ℝ)*co∈Icc L R) :
      Z i T=Z j T ∨ 4*rad+h*V+h*ρ+(h+8*T)*ρ< |Z i T-Z j T| := by
    rcases isoZ i hi with co|far
    · exact Or.inl (co.trans same.symm)
    · apply Or.inr
      rw [same]
      linarith only [far,bound,hpv]
  have sides := isoAtCoarse (2*h*V) (4*rad) (by linarith only [cr,radp]) gap
    (by simpa only [same] using leftB) (by simpa only [same] using rightB) iso' q
    (by simpa only [same] using hq) x hx y hy v hv w hw vm wm
  have K := budget.2.1
  have radius : 4*h*V*V^(κ/6000)=4*rad := by dsimp only [rad]; ring
  rw [radius] at K
  refine sides.trans ?_
  have diff : q.2+h*V-(q.1-h*V)≤4*rad+2*h*V := by
    rcases hq with hq|hq <;> rw [hq] <;> dsimp <;> linarith only [hpv]
  exact (add_le_add (max_le_max le_rfl (div_le_div_of_nonneg_right diff (add_nonneg hp.le Tp.le))) le_rfl).trans K

end KS.Stability