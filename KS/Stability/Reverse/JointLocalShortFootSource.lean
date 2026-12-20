import KS.Stability.Reverse.JointLocalShortFootPowers
import KS.Stability.FiniteIntervals.HLTrueShallowChildTube
import KS.Stability.JointWalls.TrueMovingFootPast
import KS.Stability.Estimates.ProtectedActualFootError
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Uniform physical linear source price on every short-age contact
point of this finite parent. Only the smaller natural past is used;
there is no large-age ancestor assumption. -/
theorem reverse_joint_local_short_foot_source {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a t l u f : ℝ),
      a≤t-h → 0<a-4*r^4 → f∈Ioo (l+4*h*M) (u-4*h*M) →
      (∀ s∈Icc (a-4*r^4) t,∀ z∈Icc (l-8*r) (u+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch t
      (∃ w,∀ z∈Icc l u,H f+w*(z-f)-(z-f)^2/(2*h)≤H z) →
      |physicalKSHeightLinearTerm φ hφ t (f+p*(t-epoch))|≤B*V^(2-κ/500) := by
  obtain ⟨C,c,C1,cp,c1,fixed⟩ := local_true_fixed_parent_contraction
  obtain ⟨B,B1,price⟩ := physicalKS_protected_foot_linear_error
  refine ⟨B,B1,?_⟩
  filter_upwards [reverse_joint_local_short_foot_powers hk h1 hj,
    actual_finite_HL_shallow_child_cap_of_fixed_contraction hk h1 hj C1 cp c1 fixed] with V powers shrink
  intro r h M φ hφ p epoch a t l u f past valid inside cap H supp
  let σ := V^(-κ)
  let v := V^(1-κ/1000)
  let rc := v^(-1/3:ℝ)
  obtain ⟨V1,Meq,v1,hp,σp,σ1,time,space⟩ := powers
  change 4*rc^4≤h*σ/16 at time
  change 8*rc≤h*M*σ/16 at space
  have vp := zero_lt_one.trans_le V1
  change M=V at Meq
  have mp : 0≤M := by rw [Meq]; exact vp.le
  have pos : 0≤4*h*M := by positivity
  have ix : f∈Icc l u := ⟨by linarith [inside.1],by linarith [inside.2]⟩
  obtain ⟨w,ws⟩ := supp
  have contact := finiteTwoFoot_ge_lower_parabola ix ws
  obtain ⟨q,hq,tube⟩ := shrink φ hφ p epoch a t l u f past valid inside cap
    (by change H f-twoFootEnvelopeIn H h l u f≤h*M^2*σ
        linarith only [contact,mul_nonneg (mul_nonneg hp.le (sq_nonneg M)) σp])
  let X := f+p*(t-epoch)
  have old := joint_wall_true_moving_foot_past φ hφ t t (p+q) t X 0 v v1
  have real : ProtectedActualFootPast φ hφ (p+q) t X v := by
    apply old _ _ t ⟨le_rfl,le_rfl⟩ X (by simp)
    · have ap : 0<a := by linarith only [valid,show 0≤r^4 by positivity]
      have hσ := mul_le_of_le_one_right hp.le σ1
      change 0<t-4*rc^4
      linarith only [ap,past,time,hσ,hp]
    · intro s hs x hx
      let z := x-(p+q)*(s-epoch)
      have eq : z-(f-q*(t-epoch))=x-(X+(p+q)*(s-t)) := by dsimp only [z,X]; ring
      have oldTime : t-4*rc^4≤s := hs.1
      have localCap := tube s ⟨by linarith only [oldTime,time],hs.2⟩ z
        (by rw [eq]; exact (show |x-(X+(p+q)*(s-t))|≤8*rc by simpa only [zero_add] using hx).trans space)
      simpa only [physicalKSGalileanVelocity,z,sub_add_cancel] using localCap
  have fee := price φ hφ t X X (p+q) (p+q) v 0 real real le_rfl zero_le_one
  simp only [sub_zero,one_mul,zero_mul,add_zero] at fee
  have exp : v^2=V^(2-κ/500) := by
    dsimp only [v]; rw [←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le]; congr 1; norm_num; ring
  simpa only [X,exp] using fee

end KS.Stability


