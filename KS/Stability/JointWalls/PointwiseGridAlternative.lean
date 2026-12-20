import KS.Stability.JointWalls.ShallowBirth
import KS.Stability.JointWalls.DeepGridObservation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- One fixed-layer terminal height test either supplies pointwise half-depth
on the whole moving receiver strip or installs a protected
lower-amplitude observer on the corresponding moving strip. The terminal
site may differ from the chart grid centre by one radius. -/
theorem joint_wall_pointwise_grid_alternative {κ D C c α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (C1 : 1≤C) (cp : 0<c) (c1 : c≤1)
    (parent : let d:=min (1/4:ℝ) (c^4);∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η)
    (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let v:=V^(1-κ/2000)
    let rc:=v^(-(1/3:ℝ))
    ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) (b G x₀ : ℝ),
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let a:=b-T
    let lab:=G+j.speed*(b-j.epoch)
    j.age=V^D → 0<b-j.age-4*r^4 → j.a≤b-j.age → b≤j.b →
    |G-x₀|≤W → x₀∈Ioo (j.u+8*j.age*V) (j.v-8*j.age*V) →
    (∀ s∈Icc (b-j.age-4*r^4) b,∀ z∈Icc (j.u-8*r) (j.v+8*r),|physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
    (∀ t∈Icc a b,∀ x, |x-(G+j.speed*(t-j.epoch))|≤3*W →
      j.age*V^(2-κ)/2≤j.bareObservation 0 0 t x) ∨
    ∃ (q : ℝ) (k : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection k),
      let center:=fun s=>lab+(j.speed+q)*(s-b)
      |q|≤V ∧ k.speed=j.speed+q ∧ k.epoch=b ∧ k.age=v^D ∧ k.θ=v^(-2/3-α) ∧ (k.L:ℝ)=v ∧
      (∀ s∈Ioo a b,∀ x,|x-center s|≤3*W → (s,x)∈P.domain 0 0) ∧
      (∀ s∈Icc a b,∀ x,|x-center s|≤4*W+4*(v^D)*v → ProtectedActualFootPast φ hφ (j.speed+q) s x v) ∧
      ∀ t∈Icc a b,∀ x, |x-center t|≤3*W →
        let y:=x-(j.speed+q)*(t-b)
        0<t-k.age-4*rc^4 ∧ k.a≤t-k.age-4*rc^4 ∧ t≤k.b ∧
        y∈Ioo (k.u+8*k.age*v) (k.v-8*k.age*v) ∧
        ∀ s∈Icc (t-k.age-4*rc^4) t,∀ z∈Icc (k.u-8*rc) (k.v+8*rc),
          |physicalKSGalileanVelocity φ hφ k.speed k.epoch s z|≤v := by
  obtain ⟨ct,cx,tp,xp,tiny,small,age,ratio,deep⟩ := joint_wall_deep_grid_observation Γ hg
  refine ⟨ct,cx,tp,xp,age,ratio,?_⟩
  filter_upwards [joint_wall_shallow_birth hk hk₁ D1 budget C1 cp c1 parent,eventually_ge_atTop (1:ℝ)] with V shallow v1
  intro r v rc φ hφ j b G x₀ T W a lab jage early ja jb off site cap
  have vp := zero_lt_one.trans_le v1
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have r1 : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos v1 (by norm_num))
  have M : (r^3)⁻¹=V := by dsimp only [r];rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 3,←Real.rpow_mul vp.le];norm_num;rw [Real.rpow_neg_one,inv_inv]
  have h : r^4*V^(D+4/3)=j.age := by
    dsimp only [r];rw [jage,←Real.rpow_natCast (V^(-(1/3:ℝ))) 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];congr 1; norm_num
  have power : V^(1-κ)=V*V^(-κ) := by rw [sub_eq_add_neg,Real.rpow_add vp,Real.rpow_one]
  have fee : V^(2-κ)=V^2*V^(-κ) := by rw [sub_eq_add_neg,Real.rpow_add vp,Real.rpow_two]
  have σ0 := Real.rpow_pos_of_pos vp (-κ)
  have σ1 : V^(-κ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos v1 (neg_nonpos.mpr hk.le)
  have ts : 64*T≤j.age*V^(-κ) := by
    have H := mul_le_mul_of_nonneg_right tiny (mul_pos j.hAge σ0).le
    dsimp only [T];nlinarith only [H]
  have ws : 256*W≤j.age*V*V^(-κ) := by
    have H := mul_le_mul_of_nonneg_right small (mul_pos (mul_pos j.hAge vp) σ0).le
    dsimp only [W];rw [power];nlinarith only [H]
  have tpos : 0<T := mul_pos (mul_pos tp j.hAge) σ0
  have wpos : 0<W := mul_pos (mul_pos xp j.hAge) (Real.rpow_pos_of_pos vp _)
  have ord : b-j.age≤a := by dsimp only [a];linarith only [ts,tpos,mul_le_of_le_one_right j.hAge.le σ1]
  let F:=physicalKSGalileanHeight φ hφ j.speed j.epoch b
  let defect:=F x₀-twoFootEnvelopeIn F j.age j.u j.v x₀
  by_cases large : j.age*V^(2-κ)≤defect
  · left
    have e := deep j b G x₀ r κ rp r1 hk.le
    rw [M] at e
    have pay := e v1 (by linarith only [early,ord]) (ja.trans ord) jb off ⟨site.1.le,site.2.le⟩
      (fun t ht=>cap t ⟨by linarith only [ord,ht.1],ht.2⟩) large
    intro t ht x hx
    have bound := abs_le.mp hx
    have test:=pay t ht (x-j.speed*(t-j.epoch)) ⟨by linarith only [bound.1],by linarith only [bound.2]⟩
    simpa only [sub_add_cancel] using test
  · right
    have e := shallow φ hφ j.speed j.epoch (b-j.age) b j.u j.v x₀ lab T W (v^(-2/3-α))
    dsimp only at e
    change (r^3)⁻¹=V at M
    rw [show ((V^(-(1/3:ℝ)))^3)⁻¹=V from M,show (V^(-(1/3:ℝ)))^4*V^(D+4/3)=j.age from h] at e
    have inside : x₀∈Ioo (j.u+4*j.age*V) (j.v-4*j.age*V) := by
      exact ⟨by nlinarith only [site.1,mul_pos j.hAge vp],by nlinarith only [site.2,mul_pos j.hAge vp]⟩
    have near : |lab-(x₀+j.speed*(b-j.epoch))|≤W := by
      simpa only [lab,add_sub_add_right_eq_sub] using off
    have low : defect≤j.age*V^2*V^(-κ) := by
      have H := (lt_of_not_ge large).le
      simpa only [fee,mul_assoc] using H
    exact e tpos.le ts wpos ws near le_rfl early inside cap low
end KS.Stability
