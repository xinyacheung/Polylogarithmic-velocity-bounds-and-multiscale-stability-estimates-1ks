import KS.Stability.Reverse.JointShapeSeparatedSamples
open Set MeasureTheory
namespace KS.Stability

private theorem from_witness {f : ℝ → ℝ} (df : Differentiable ℝ f)
    {l u x B C : ℝ} (hx : x∈Icc l u) (bx : |f x|≤B)
    (bound : ∀ z∈Icc l u,|deriv f z|≤C) (cp : 0≤C) :
    ∀ z∈Icc l u, |f z|≤B+(u-l)*C := by
  intro z hz
  have K := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => df z)
    (fun z hz => (by simpa only [Real.norm_eq_abs] using bound z hz : ‖deriv f z‖≤C))
    (convex_Icc l u) hx hz
  simp only [Real.norm_eq_abs] at K
  have dist : |z-x|≤u-l := abs_le.mpr ⟨by linarith [hz.1,hx.2],by linarith [hx.1,hz.2]⟩
  have tri := abs_add_le (f z-f x) (f x)
  rw [sub_add_cancel] at tri
  nlinarith only [K,tri,bx,mul_le_mul_of_nonneg_left dist cp]

/-- Recover the first three jets of the actual curvature field on an interior
window from its squared integral and its fourth derivative. All samples are
inside the same window and are produced by actual minima and mean values. -/
theorem reverse_joint_shape_interior_jets (f : ℝ → ℝ) (cf : ContDiff ℝ 4 f)
    {l s E C : ℝ} (sp : 0<s) (ep : 0≤E) (cp : 0≤C) :
    let I := Icc l (l+16*s)
    (∫ x in l..(l+16*s), f x^2)≤s*E^2 →
    (∀ x∈I,|iteratedDeriv 4 f x|≤C) →
    ∀ x∈I, |f x|≤33825*E+65536*s^4*C ∧
      |deriv f x|≤2114*E/s+4096*s^3*C ∧
      |iteratedDeriv 2 f x|≤132*E/s^2+256*s^2*C := by
  intro I en high
  have f1 : Differentiable ℝ f := cf.differentiable (by decide)
  have f2 := cf.differentiable_iteratedDeriv (m:=1) (by decide)
  have f3 := cf.differentiable_iteratedDeriv (m:=2) (by decide)
  have f4 := cf.differentiable_iteratedDeriv (m:=3) (by decide)
  simp only [iteratedDeriv_one] at f2
  have base : shapeSamples f 8 l (2*s) s E := by
    intro i hi
    have ir : (i:ℝ)≤7 := by exact_mod_cast (show i≤7 by omega)
    have n0 : 0≤(i:ℝ) := Nat.cast_nonneg _
    let a := l+(i:ℝ)*(2*s)
    have al : l≤a := by dsimp [a]; linarith only [mul_nonneg n0 (show 0≤2*s by positivity)]
    have au : a+s≤l+16*s := by dsimp [a]; nlinarith only [mul_nonneg (sub_nonneg.mpr ir) sp.le,sp.le]
    have w := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun x => f x^2) al
      (show a≤a+s by linarith) au (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((cf.continuous.pow 2).intervalIntegrable ..)
    obtain ⟨x,hx,bx⟩ := reverse_joint_shape_sample_from_curvature f cf.continuous sp ep (w.trans en)
    refine ⟨x,⟨hx.1,?_⟩,bx⟩
    push_cast
    dsimp [a] at hx
    linarith only [hx.2]
  have lev1 := reverse_joint_shape_sample_pair (N:=4) f1 sp ep base
  have lev2 := reverse_joint_shape_sample_pair (N:=2) f2 sp (by positivity) lev1
  have lev3 := reverse_joint_shape_sample_pair (N:=1) (B:=2*(2*E/s)/s) f3 sp (by positivity)
    (show shapeSamples (iteratedDeriv 2 f) 2 l _ s _ by simpa [iteratedDeriv_succ,iteratedDeriv_zero] using lev2)
  obtain ⟨z0,h0,v0⟩ := base 0 (by decide)
  obtain ⟨z1,h1,v1⟩ := lev1 0 (by decide)
  obtain ⟨z2,h2,v2⟩ := lev2 0 (by decide)
  obtain ⟨z3,h3,v3⟩ := lev3 0 (by decide)
  norm_num at h0 h1 h2 h3
  have zI {z d : ℝ} (h : l≤z ∧ z≤l+d-s) (hd : d≤16*s) : z∈I := ⟨h.1,by linarith only [h.2,hd,sp.le]⟩
  have J3 := from_witness f4 (zI h3 (by linarith)) (by simpa [iteratedDeriv_succ] using v3)
    (by simpa only [iteratedDeriv_succ] using high) cp
  have J2 := from_witness f3 (zI h2 (by linarith)) (by simpa [iteratedDeriv_succ,iteratedDeriv_zero] using v2)
    (by simpa only [←iteratedDeriv_succ] using J3) (by ring_nf; positivity)
  have J1 := from_witness f2 (zI h1 (by linarith)) v1
    (by simpa [iteratedDeriv_succ,iteratedDeriv_zero] using J2) (by ring_nf; positivity)
  have J0 := from_witness f1 (zI h0 (by linarith)) v0 J1 (by ring_nf; positivity)
  intro x hx
  refine ⟨(J0 x hx).trans_eq ?_,(J1 x hx).trans_eq ?_,(J2 x hx).trans_eq ?_⟩ <;> field_simp <;> ring
end KS.Stability


