import KS.Stability.FiniteIntervals.HLTrueShallowChildTube
import KS.Stability.JointWalls.ShallowRestartRoom
import KS.Stability.JointWalls.TrueMovingFootPast
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Moving cylinder centered at the same actual terminal foot at every scale. -/
def HLFootBox (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t X p V D : ℝ) : Prop :=
  let r:=V^(-(1/3:ℝ))
  0<t-V^D-4*r^4 ∧ ∀ s∈Icc (t-V^D-4*r^4) t,∀ x,
    |x-(X+p*(s-t))|≤5*V^D*V+8*r → |physicalKSHeightSlope φ hφ s x-p|≤V

theorem finite_HL_foot_restart {κ D : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) : ∀ᶠ V : ℝ in atTop,
    let h:=V^D
    let r:=V^(-(1/3:ℝ))
    let v:=V^(1-κ/2000)
    1≤V ∧ 1≤v ∧ v^D≤h ∧ 5*v^D*v≤4*h*V ∧
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch t l u y : ℝ),
    0<t-h-4*r^4 → y∈Ioo (l+4*h*V) (u-4*h*V) →
    (∀ s∈Icc (t-h-4*r^4) t,∀ z∈Icc (l-8*r) (u+8*r), |physicalKSGalileanVelocity φ hφ p epoch s z|≤V) →
    let F:=physicalKSGalileanHeight φ hφ p epoch t
    F y≤twoFootEnvelopeIn F h l u y →
    ∃ q, |q|≤V ∧ HLFootBox φ hφ t (y+p*(t-epoch)) (p+q) v D := by
  obtain ⟨C,c,C1,cp,c1,fixed⟩ := local_true_fixed_parent_contraction
  have g₁ : (1-κ/2000)*(D+2/3)<D-κ := by nlinarith only [budget,hk]
  have g₂ : (1-κ/2000)*(D+5/3)<D+1-κ := by nlinarith only [budget,hk]
  filter_upwards [joint_wall_shallow_restart_room (N:=8) hk hk₁ D1 (by norm_num) budget C1 cp c1 fixed,
    finite_HL_child_ambient_powers (N:=8) hk hk₁ D1 (by norm_num) g₁ g₂] with V step powers
  intro h r v
  obtain ⟨V1,v1,rp,_,_,_,time,space⟩ := powers
  have vp:=zero_lt_one.trans_le V1
  have wp:=zero_lt_one.trans_le v1
  have M : ((V^(-(1/3:ℝ)))^(3:ℕ))⁻¹=V := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le];norm_num;rw [Real.rpow_neg_one,inv_inv]
  have age : (V^(-(1/3:ℝ)))^(4:ℕ)*V^(D+4/3)=h := by
    dsimp only [h];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];congr 1; norm_num
  dsimp only at step space
  rw [age,M] at step space
  have vv : v≤V := (Real.rpow_le_rpow_of_exponent_le V1 (show 1-κ/2000≤(1:ℝ) by linarith)).trans_eq (Real.rpow_one _)
  have size := Real.rpow_le_rpow (le_of_lt wp) vv (zero_le_one.trans D1)
  have Vh : 0<h := Real.rpow_pos_of_pos vp _
  have small : V^(-κ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr hk.le)
  have prod : v^D*v≤v^(D+5/3) := by
    rw [show v^D*v=v^(D+1) by rw [Real.rpow_add wp,Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le v1 (by linarith)
  have charge : 5*v^D*v≤4*h*V := by
    have H := mul_le_mul_of_nonneg_left small (mul_nonneg Vh.le vp.le)
    have c0 : 0≤8*(v^(-(1/3:ℝ))) := by positivity
    have H2 : 0≤v^(D+5/3) := Real.rpow_nonneg wp.le _
    nlinarith only [space,H,prod,c0,H2,mul_nonneg Vh.le vp.le]
  refine ⟨V1,v1,size,charge,?_⟩
  intro φ hφ p epoch t l u y early interior cap F contact
  obtain ⟨pos,q,shift,tube⟩ := step φ hφ p epoch (t-h) t l u y (y+p*(t-epoch)) 0 0
    le_rfl (by rw [mul_zero];positivity) le_rfl (by rw [mul_zero];positivity) (by simp) le_rfl early interior cap
    ((sub_nonpos.mpr contact).trans (by positivity))
  refine ⟨q,shift,?_⟩
  have va : v^D≤v^(D+2/3) := Real.rpow_le_rpow_of_exponent_le v1 (by linarith)
  have va0 : 0≤v^(D+2/3) := Real.rpow_nonneg wp.le _
  have P0 : 0≤v^(D+5/3) := Real.rpow_nonneg wp.le _
  constructor
  · linarith only [pos,va,va0]
  · intro s hs x hx
    apply tube s ⟨by linarith only [hs.1,va,va0],hs.2⟩ x
    linarith only [hx,prod,P0]
end KS.Stability
