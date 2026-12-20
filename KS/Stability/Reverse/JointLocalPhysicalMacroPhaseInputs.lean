import KS.Stability.Reverse.JointLocalPhysicalIsolatedSidesOn
import KS.Stability.Reverse.JointLocalLabSidesSpread
import KS.Stability.Reverse.JointLocalMacroMeasuredBudget
import KS.Stability.Reverse.JointLocalLabHeight
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All input fields for the true sampled phase on the lab flanks of
one isolated actual mark, uniformly throughout the parent macro-grid. -/
theorem reverse_joint_local_physical_macro_phase_inputs {κ θ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (ht : θ<κ/12000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let rad := h*V*V^(κ/6000)
    let step := T₀*V^(1-κ/6000)
    ∀ T∈Icc T₀ (2*T₀),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s a b L R o : ℝ),
      0<s-h-4*r^4 → L≤R →
      a+(5*h+T)*V<L-V*T → R+V*T<b-(5*h+T)*V →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤V) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      ∀ Z : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
          (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z i t-Z i u|≤V*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i)) →
        ∀ i₀ : ℤ,o+i₀*step∈Icc L R →
        let z := Z i₀ T
        let shift := p*(s+T-epoch)
        let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
        L≤z-4*rad-2*h*V-V*T → z+4*rad+2*h*V+V*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → Z i T=z ∨ 4*rad+2*h*V< |Z i T-z|) →
        let Zlab := z+shift
        let K := V^(1-κ/12000)
        (∀ x,|x-Zlab|≤4*rad → |physicalKSHeightSlope φ hφ (s+T) x-p|≤V) ∧
        (∀ x∈Icc (a+shift) (b+shift),∀ y∈Icc (a+shift) (b+shift),|G x-G y|≤V*|x-y|) ∧
        Icc (Zlab-4*rad) (Zlab+4*rad)⊆Ioo (a+shift+4*h*V) (b+shift-4*h*V) ∧
        ∀ q∈({(Zlab+2*h*V,Zlab+4*rad),(Zlab-4*rad,Zlab-2*h*V)} : Set (ℝ×ℝ)),
        ∀ x∈Icc (q.1-h*V) (q.2+h*V),∀ y∈Icc (q.1-h*V) (q.2+h*V),
        ∀ l∈Icc (a+shift) (b+shift),∀ f∈Icc (a+shift) (b+shift),
        (∀ w∈Icc (a+shift) (b+shift),shallowForesightAction G h x l≤shallowForesightAction G h x w) →
        (∀ w∈Icc (a+shift) (b+shift),shallowForesightAction G h y f≤shallowForesightAction G h y w) →
        |(x-l)/h-(y-f)/h|≤K := by
  obtain ⟨B,hB,source⟩ := reverse_joint_local_physical_isolated_sides_on hk h1 hj
  have Bp := zero_lt_one.trans_le hB
  have Np : (0:ℝ)<1 := zero_lt_one
  have u : 0<κ/6000 := by positivity
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj,
    reverse_joint_local_macro_measured_budget (A:=4) hk ht (by norm_num) Bp Np (show (0:ℝ)≤1 by norm_num),
    (tendsto_rpow_atTop u).eventually (eventually_ge_atTop (2:ℝ))] with V paid power budget large
  intro r h T₀ rad step T hT φ hφ p epoch s a b L R o past LR low high cap H
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change ((r^3)⁻¹:ℝ)=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have Tp₀ : 0<T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have Tp := Tp₀.trans_le hT.1
  have sp : 0<step := mul_pos Tp₀ (Real.rpow_pos_of_pos vp _)
  have radp : 0<rad := mul_pos (mul_pos hp vp) (Real.rpow_pos_of_pos vp _)
  have cr : 2*h*V≤rad := by dsimp only [rad]; nlinarith only [mul_le_mul_of_nonneg_left large (mul_nonneg hp.le vp.le)]
  change ∀ φ hφ p epoch s T a b L R o step, _ at paid
  have mEq : ((V^(-(1/3:ℝ)))^3)⁻¹=V := me
  have hEq : (V^(-(1/3:ℝ)))^4*V^j=h := rfl
  simp only [mEq,hEq] at paid
  intro Z grid
  have isolated := paid φ hφ p epoch s T a b L R o step Tp sp past LR low high cap Z grid
  intro i hi z shift G left right iso Zlab K
  let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
  have bound : h*ρ+(h+8*T)*ρ≤h*V/2 := (budget h hp T hT).1
  have hpv := mul_pos hp vp
  have rr : 0≤(h+8*T)*ρ := mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have gap : h*V+h*ρ+(h+8*T)*ρ<2*h*V := by linarith only [bound,hpv]
  have leftB : L≤z-4*rad-h*V-h*ρ-V*T := by linarith only [left,bound,hpv,rr]
  have rightB : z+4*rad+h*V+h*ρ+V*T≤R := by linarith only [right,bound,hpv,rr]

  have sides := isolated i hi (2*h*V) (4*rad) (by linarith only [cr,radp]) gap
    leftB rightB (by
      intro i hi
      rcases iso i hi with co|far
      · exact Or.inl co
      · apply Or.inr; change 4*rad+h*V+h*ρ+(h+8*T)*ρ< |Z i T-z|; linarith only [far,bound,hpv])
  have spread := reverse_joint_local_lab_sides_spread G (show 0≤2*h*V by positivity) (add_pos hp Tp).le sides
  have fee := (budget h hp T hT).2.1
  have same : 4*h*V*V^(κ/6000)=4*rad := by dsimp only [rad]; ring
  rw [same] at fee
  have vpT := mul_pos vp Tp
  have room : Icc (z-4*rad) (z+4*rad)⊆Ioo (a+4*h*V) (b-4*h*V) := by
    intro x hx; constructor <;> nlinarith only [hx.1,hx.2,left,right,low,high,hpv,vpT]
  have rpos : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rpos.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have core (u : ℝ) (hu : u∈Icc (s-4*r^4) (s+T)) (y : ℝ) (hy : y∈Icc (a-8*r) (b+8*r)) :=
    cap u ⟨by linarith only [hu.1,hp],hu.2⟩ y hy
  have capM (u : ℝ) (hu : u∈Icc (s-4*r^4) (s+T)) (y : ℝ) (hy : y∈Icc (a-8*r) (b+8*r)) :
      |physicalKSGalileanVelocity φ hφ p epoch u y|≤(r^3)⁻¹ := by rw [me]; exact core u hu y hy
  obtain ⟨_,lip⟩ := reverse_joint_local_parent_height φ hφ p epoch rpos small start capM
  have tl := lip T ⟨Tp.le,le_rfl⟩
  rw [me] at tl
  have lab := reverse_joint_local_lab_height φ hφ p epoch (s+T) z a b h V (4*rad) hpv.le (fun x hx =>
    cap (s+T) ⟨by linarith only [hp,Tp,pow_nonneg rpos.le 4],le_rfl⟩ x
      ⟨by linarith only [hx.1,rpos],by linarith only [hx.2,rpos]⟩) tl room
  refine ⟨lab.1,lab.2.1,lab.2.2,?_⟩
  intro q hq x hx y hy l hl f hf lm fm
  exact (spread q hq x hx y hy l hl f hf lm fm).trans fee

end KS.Stability

