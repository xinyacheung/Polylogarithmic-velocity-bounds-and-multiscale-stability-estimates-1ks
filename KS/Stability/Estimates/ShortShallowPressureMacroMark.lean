import KS.Stability.Estimates.ShortShallowPhysicalPressure
import KS.Stability.Reverse.JointLocalMacroDeepDichotomy
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On one fixed macro-grid every physical point of high positive pressure
is a captured mature label. This uses the short-age shallow estimate at the
point itself and does not ask for a transfer from a long-age envelope gap. -/
theorem short_positive_pressure_macro_mark {κ θ j loss : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) (θp : 0<θ) (ht : 2*θ<κ/12000)
    (gap : loss < (4/3:ℝ)*θ/1000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κ/3000)
    let S := 2*T₀
    let rad := h*V*V^(κ/6000)
    let step := T₀*V^(1-κ/6000)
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
          V^(4/3-loss)/4096 < deriv (physicalKSHeightSlope φ hφ (s+T)) (x+p*(s+T-epoch)) →
          ∃ i : ℤ,o+i*step∈Icc L R ∧ |Y i T-x|≤h*V ∧
            (∃ α∈Icc L R,∃ β∈Icc L R,step<β-α ∧ ∀ k : ℤ,o+k*step∈Ioo α β → Y k T=Y i T) ∧
            ((∃ k : ℤ,o+k*step∈Icc L R ∧ Y k T≠Y i T ∧ |Y k T-Y i T|≤4*rad+2*h*V) ∨
              ∀ rp : 0<rad,V^(1-2*θ)/2≤physicalTwoFlankHalfJump φ hφ rad rp (s+T) (Y i T+p*(s+T-epoch))) := by
  have t1 : θ ≤ 1 := by linarith only [ht,h1]
  have tj : (211/200:ℝ)*θ<j := by linarith only [ht,hj,hk]
  filter_upwards [reverse_joint_local_macro_deep_dichotomy hk h1 hj θp ht,
    short_shallow_physical_pressure θp t1 tj gap,
    reverse_joint_local_short_foot_powers θp t1 tj] with V macroPaid shallow power
  intro r h T₀ S rad step φ hφ p epoch s a b L R o early lr left right H cap
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change (r^3)⁻¹=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have tpos : 0 < T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have radp : 0 ≤ rad := by dsimp only [rad]; positivity
  obtain ⟨Y,marks,deep⟩ := macroPaid φ hφ p epoch s a b L R o early lr left right cap
  refine ⟨Y, marks, ?_⟩
  intro T tIn x lo hi hot
  apply deep T tIn x lo hi
  by_contra! mild
  have t0 := tpos.le.trans tIn.1
  have st : 0≤S := t0.trans tIn.2
  have inside : x ∈ Ioo (a+4*h*V) (b-4*h*V) := by
    constructor <;> nlinarith only [lo,hi,left,right,radp,mul_nonneg hp.le vp.le,mul_nonneg vp.le t0,mul_nonneg vp.le st]
  have small := shallow φ hφ p epoch (s-h) (s+T) a b x (by linarith only [t0]) early
    (by change x ∈ Ioo (a+4*h*(r^3)⁻¹) (b-4*h*(r^3)⁻¹); rwa [me]) (fun u hu y hy => by
      rw [me]
      exact cap u ⟨hu.1,by linarith only [hu.2,tIn.2]⟩ y hy)
  have eq : h*V^2*V^(-θ)=h*V^(2-θ) := by
    rw [mul_assoc, ←Real.rpow_natCast V 2, ←Real.rpow_add vp]; norm_num [sub_eq_add_neg]
  have paid := small (by rw [me,eq]; exact mild.le)
  exact (not_lt_of_ge ((le_abs_self _).trans paid)) hot


end KS.Stability
