import KS.Stability.Reverse.JointLocalShortFootSource

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Every short-age shallow point has small *physical* pressure at the same
endpoint. The constants are selected before the background and the parent.
The shallow sampling exponent is independent of the target depth loss. -/
theorem short_shallow_physical_pressure {θ j loss : ℝ} (ht : 0<θ)
    (ht1 : θ≤1) (hj : (211/200:ℝ)*θ<j) (gap : loss < (4/3:ℝ)*θ/1000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a t l u f : ℝ),
      a≤t-h → 0<a-4*r^4 → f∈Ioo (l+4*h*M) (u-4*h*M) →
      (∀ s∈Icc (a-4*r^4) t,∀ z∈Icc (l-8*r) (u+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch t
      H f-twoFootEnvelopeIn H h l u f≤h*M^2*V^(-θ) →
      |deriv (physicalKSHeightSlope φ hφ t) (f+p*(t-epoch))| ≤ V^(4/3-loss)/4096 := by
  obtain ⟨B,hB,jets⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  let e := (1-θ/1000)*(1+(1:ℝ)/3)
  have ep : 0 < 4/3-loss-e := by dsimp [e]; linarith only [gap]
  filter_upwards [reverse_joint_local_short_foot_powers ht ht1 hj,
    finite_HL_true_shallow_child_tube ht ht1 hj,
    (tendsto_rpow_atTop ep).eventually (eventually_ge_atTop (4096*B))] with V powers shrink big
  intro r h M φ hφ p epoch a t l u f past valid inside cap H shallow
  let σ := V^(-θ)
  let v := V^(1-θ/1000)
  let rc := v^(-1/3:ℝ)
  obtain ⟨V1,_,v1,hp,_,σ1,time,space⟩ := powers
  change 4*rc^4≤h*σ/16 at time
  change 8*rc≤h*M*σ/16 at space
  obtain ⟨q,_,tube⟩ := shrink φ hφ p epoch a t l u f past valid inside cap shallow
  let X := f+p*(t-epoch)
  have real : ProtectedActualFootPast φ hφ (p+q) t X v := by
    apply joint_wall_true_moving_foot_past φ hφ t t (p+q) t X 0 v v1 _ _ t ⟨le_rfl,le_rfl⟩ X (by simp)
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
  have jet := jets φ hφ (p+q) t X v real.1 real.2.1 real.2.2 1 (by norm_num)
  have vp := zero_lt_one.trans_le V1
  have fee := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le e)
  rw [←Real.rpow_add vp,sub_add_cancel] at fee
  have eq : v^(1+(1:ℝ)/3)=V^e := (Real.rpow_mul vp.le _ _).symm
  simp only [iteratedDeriv_one,Nat.cast_one,eq] at jet
  change |deriv (physicalKSHeightSlope φ hφ t) X| ≤ _
  linarith only [jet,fee]

end KS.Stability
