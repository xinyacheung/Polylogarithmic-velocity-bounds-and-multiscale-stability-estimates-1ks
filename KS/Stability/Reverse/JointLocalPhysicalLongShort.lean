import KS.Stability.Reverse.JointLocalShortFootSource
import KS.Stability.Reverse.JointLocalLongShortComparison
import KS.Stability.FiniteIntervals.HLPhysicalShortAge
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- S2 on a true Galilean parent: compare the short terminal value with
the longer value at a common early slice, with a strict power saving in
the true source cap. All constants are chosen before the solution,
the common early slice, the receiver or the elapsed time. -/
theorem reverse_joint_local_physical_long_short {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s T l u X : ℝ),
      0<T → 0<s-h-4*r^4 → X∈Ioo (l+(5*h+T)*M) (u-(5*h+T)*M) →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (l-8*r) (u+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      |finiteProtectedHLValue (H (s+T)) l u h X-
        finiteProtectedHLValue (H s) l u (h+T) X|≤(B*V^(2-κ/500))*T := by
  obtain ⟨B,hB,source⟩ := reverse_joint_local_short_foot_source hk h1 hj
  obtain ⟨J,J1,jet⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj] with V paid power
  intro r h M φ hφ p epoch s T l u X Tp past inside cap H
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mp : 0≤M := by rw [me]; exact vp.le
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have sp : 0<s := by linarith only [start,pow_nonneg rp.le 4]
  have cap' (t : ℝ) (ht : t∈Icc (s-4*r^4) (s+T)) (z : ℝ) (hz : z∈Icc (l-8*r) (u+8*r)) :=
    cap t ⟨by linarith only [ht.1,hp],ht.2⟩ z hz
  have field (t : ℝ) (ht : t∈Icc s (s+T)) (x : ℝ) (hx : x∈Icc l u) :
      |physicalKSGalileanVelocity φ hφ p epoch t x|≤M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^6 := by
    have q := jet φ hφ p epoch rp small start cap' t ht x hx
    refine ⟨cap' t ⟨by linarith only [ht.1,pow_nonneg rp.le 4],ht.2⟩ x
      ⟨by linarith only [hx.1,rp],by linarith only [hx.2,rp]⟩,?_,q 3 (by decide)⟩
    simpa only [iteratedDeriv_one] using q 1 (by decide)
  obtain ⟨space,time⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p epoch sp field
  let G := fun t => H (s+t)
  let U := fun t => physicalKSGalileanVelocity φ hφ p epoch (s+t)
  let e := fun (t x : ℝ) => physicalKSHeightLinearTerm φ hφ (s+t) (x+p*((s+t)-epoch))
  have trueTime (t : ℝ) (ht : t∈Icc 0 T) : s+t∈Icc s (s+T) := by constructor <;> linarith [ht.1,ht.2]
  have st (t : ℝ) (ht : t∈Ioo 0 T) : 0<s+t := add_pos sp ht.1
  have thin : X∈Ioo (l+(h+T)*M) (u-(h+T)*M) := by
    constructor <;> nlinarith only [inside.1,inside.2,mul_nonneg hp.le mp]
  have result := reverse_joint_local_long_short_comparison G U e (K:=J/r^4+J/r^6+M^2/2)
    hp Tp mp (by positivity) thin (fun t ht => space _ (trueTime t ht))
    (fun t ht q hq x hx => by simpa only [add_sub_add_left_eq_sub] using time _ (trueTime t ht) _ (trueTime q hq) x hx)
    (fun t ht x _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch _ x (st t ht))
    (fun t ht x _ => by
      have D := (hasDerivAt_physicalKSGalileanHeight_time φ hφ p epoch (st t ht) x).comp t ((hasDerivAt_id t).const_add s)
      simpa only [Function.comp_def,id_eq,mul_one] using D)
    (E:=B*V^(2-κ/500)) (by
      intro t ht f hf far w support
      have foot : f∈Ioo (l+4*h*M) (u-4*h*M) := by
        constructor <;> nlinarith only [inside.1,inside.2,(abs_le.mp far).1,(abs_le.mp far).2]
      exact paid φ hφ p epoch (s-h) (s+t) l u f (by linarith only [ht.1]) past foot
        (fun v hv => cap v ⟨hv.1,by linarith only [hv.2,ht.2]⟩) ⟨w,support⟩)
  simpa only [G,add_zero] using result

end KS.Stability

