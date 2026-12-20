import KS.Stability.DeepWings.ActualForesightLongShort
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The longer height comparison controls every forward rise selected
from the actual short-age feet at two strictly ordered locations. -/
theorem reverse_joint_receiver_foresight_order (F G : ℝ → ℝ) {h L E b x y p q : ℝ}
    (hp : 0<h) (Lp : 0<L) (Ep : 0≤E) (bp : 0<b) (xy : x<y)
    (cf : ConcaveOn ℝ (Icc x y) (fun z => G z-z^2/(2*L)))
    (close : ∀ z∈Icc x y,|F z-G z|≤E)
    (left : ∀ z,F z≤F x+p*(z-x)+(z-x)^2/(2*h))
    (right : ∀ z,F z≤F y+q*(z-y)+(z-y)^2/(2*h)) :
    q-p≤(y-x)/L+4*E/b+2*b/h := by
  have dy : 0<y-x := sub_pos.mpr xy
  by_cases small : y-x≤2*b
  · have D := add_le_add (left y) (right x)
    have v : (q-p)*(y-x)≤((y-x)/h)*(y-x) := by
      rw [show x-y=-(y-x) by ring,neg_sq] at D
      linarith only [D,show ((y-x)/h)*(y-x)=2*((y-x)^2/(2*h)) by field_simp [hp.ne']]
    calc
      _ ≤ (y-x)/h := (mul_le_mul_iff_left₀ dy).mp v
      _ ≤ 2*b/h := div_le_div_of_nonneg_right small hp.le
      _ ≤ _ := by linarith only [div_nonneg dy.le Lp.le,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) Ep) bp.le]
  have sep : 2*b<y-x := lt_of_not_ge small
  let c := b/(y-x)
  have cp : 0≤c := div_nonneg bp.le dy.le
  have c1 : c≤1 := (div_le_one dy).2 (by linarith only [sep,bp])
  have xa : (1-c)*x+c*y=x+b := by
    calc
      _ = x+c*(y-x) := by ring
      _ = _ := by dsimp only [c]; rw [div_mul_cancel₀ _ dy.ne']
  have ya : c*x+(1-c)*y=y-b := by
    calc
      _ = y-c*(y-x) := by ring
      _ = _ := by dsimp only [c]; rw [div_mul_cancel₀ _ dy.ne']
  have gl := cf.2 (show x∈Icc x y from ⟨le_rfl,xy.le⟩) (show y∈Icc x y from ⟨xy.le,le_rfl⟩) (sub_nonneg.mpr c1) cp (by ring : 1-c+c=1)
  have gr := cf.2 (show x∈Icc x y from ⟨le_rfl,xy.le⟩) (show y∈Icc x y from ⟨xy.le,le_rfl⟩) cp (sub_nonneg.mpr c1) (by ring : c+(1-c)=1)
  simp only [smul_eq_mul] at gl gr
  rw [xa] at gl
  rw [ya] at gr
  have gf := add_le_add gl gr
  have rise : G y-G (y-b)-(G (x+b)-G x)≤((y-x)-b)*b/L := by
    apply (mul_le_mul_iff_right₀ Lp).mp
    have N := mul_le_mul_of_nonneg_right gf Lp.le
    field_simp [Lp.ne'] at N ⊢
    nlinarith only [N]
  have left' := left (x+b)
  rw [show x+b-x=b by ring] at left'
  have right' := right (y-b)
  rw [show y-b-y= -b by ring,neg_sq] at right'
  have toG (u : ℝ) (hu : u∈Icc x y) : F u-G u≤E := (le_abs_self _).trans (close u hu)
  have fromG (u : ℝ) (hu : u∈Icc x y) : G u-F u≤E := by
    rw [←neg_sub]
    exact (neg_le_abs _).trans (close u hu)
  have pair : (q-p)*b≤((y-x)-b)*b/L+4*E+b^2/h := by
    nlinarith only [left',right',rise,toG y ⟨xy.le,le_rfl⟩,toG x ⟨le_rfl,xy.le⟩,fromG (y-b) ⟨by linarith,by linarith⟩,fromG (x+b) ⟨by linarith,by linarith⟩,
      show b^2/h=2*(b^2/(2*h)) by field_simp [hp.ne']]
  calc
    _ ≤ ((y-x)-b)/L+4*E/b+b/h := by
      apply (mul_le_mul_iff_left₀ bp).mp
      calc
        _ ≤ ((y-x)-b)*b/L+4*E+b^2/h := pair
        _ = _ := by field_simp [bp.ne',Lp.ne',hp.ne']
    _ ≤ _ := by
      have A : ((y-x)-b)/L≤(y-x)/L := div_le_div_of_nonneg_right (sub_le_self _ bp.le) Lp.le
      have B : b/h≤2*b/h := div_le_div_of_nonneg_right (by linarith only [bp]) hp.le
      linarith only [A,B]


end KS.Stability

