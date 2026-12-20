import KS.Stability.FiniteIntervals.HLReentryParentCriterion
import KS.Stability.FiniteIntervals.HLReentrySchedule
import KS.Stability.FiniteIntervals.HLActualShallowPhysicalMass
import KS.Stability.FiniteIntervals.HLReentryActualPoint
open Set Filter MeasureTheory SchwartzMap Finset
namespace KS.Stability
/-- Conditional only on the uniform genuine finite-parent terminal
contraction: an actual shallow parent cuts the velocity cap on a whole
physical child tube, using one common Galilean speed for all its points. -/
theorem finite_HL_actual_shallow_child_tube {κ j C d l F₀ η : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) (C1 : 1≤C) (dp : 0<d) (dsmall : d≤1/2)
    (lp : 0<l) (lpaid : l≤d^5) (lq : l≤1/4) (rate : d^21≤l^4) (ep : 0<η)
    (parent : KSLocalParentContraction C d l F₀ η) :
    ∃ E : ℝ,0<E ∧ ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let L := V^(κ/20)
      let σ := V^(-κ)
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ : ℝ),
      a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*σ →
      ∃ q : ℝ, |q|≤M ∧
        ∀ s∈Icc (b-h*σ/16) b,∀ z,|z-(x₀-q*(b-epoch))|≤h*M*σ/16 →
        r^3*|physicalKSGalileanVelocity φ hφ (p+q) epoch s z|≤E*L^(-(1/30:ℝ)) := by
  obtain ⟨K,_,K1,_,first⟩ := finite_HL_actual_shallow_physical_mass hk hk₁ hj
  obtain ⟨J,J1,iterate⟩ := finite_HL_reentry_from_parent_criterion
  obtain ⟨Hjet,H1,point⟩ := finite_HL_reentry_actual_point
  let F := max (max 1 F₀) (d*l)⁻¹
  have F1 : 1≤F := (le_max_left 1 F₀).trans (le_max_left ..)
  have f0 : F₀≤F := (le_max_right 1 F₀).trans (le_max_left ..)
  have grow : 1≤d*l*F := by rw [mul_comm (d*l) F]; exact (inv_le_iff_one_le_mul₀ (mul_pos dp lp)).mp (le_max_right ..)
  let Z := 16*F^4*K^21
  let E := ((4*Hjet)^5*Z)^(1/15:ℝ)
  have Zp : 0<Z := by dsimp only [Z]; positivity
  have Ep : 0<E := Real.rpow_pos_of_pos (by positivity) _
  have schedule := finite_HL_reentry_schedule hk hk₁ hj F1 K1 C1 J1 dp dsmall lp lpaid lq rate ep grow
  refine ⟨E,Ep,?_⟩
  filter_upwards [first,schedule,eventually_ge_atTop (1:ℝ)] with V firstV sche hV
  intro r h M L σ φ hφ p epoch a b u v x₀ oldtime past inside cap H shallow
  obtain ⟨q,hq,unit⟩ := firstV φ hφ p epoch a b u v x₀ oldtime past inside cap shallow
  refine ⟨q,hq,?_⟩
  intro t ht x hx
  let k := K*L^(1/6:ℝ)
  let B := k*L/2
  let kN := fun i : ℕ => d^i*k
  let BN := fun i : ℕ => (d*l)^i*B
  let X := x₀-q*(b-epoch)
  let D := h*σ/8
  let S := h*M*σ/8
  let Y := x+q*(t-epoch)
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have lpw : 0<L := Real.rpow_pos_of_pos vp _
  have hp : 0<h := mul_pos (pow_pos rp _) (Real.rpow_pos_of_pos vp _)
  have Mp : 0<M := inv_pos.mpr (pow_pos rp _)
  have sp : 0<σ := Real.rpow_pos_of_pos vp _
  have σ1 : σ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hV (neg_nonpos.mpr hk.le)
  have kp : 0<k := mul_pos (zero_lt_one.trans_le K1) (Real.rpow_pos_of_pos lpw _)
  have bp : 0<B := by dsimp only [B]; positivity
  have r1 : r^2≤1 := (finite_HL_first_parameter_prices hV hk hk₁).2.1
  have old' : a≤b-D := by
    have H := mul_le_mul_of_nonneg_left σ1 hp.le
    dsimp only [D]; nlinarith only [H,oldtime,hp]
  have span : S+M*D≤h*M/4 := by
    dsimp only [S,D]; nlinarith only [mul_le_mul_of_nonneg_left σ1 (mul_nonneg hp.le Mp.le)]
  have left : u≤x₀-(S+M*D) := by nlinarith only [inside.1,span,mul_pos hp Mp]
  have right : x₀+(S+M*D)≤v := by nlinarith only [inside.2,span,mul_pos hp Mp]
  have one := iterate C1 dp lp parent φ hφ p q epoch a b u v x₀ r k B D S rp r1 past kp bp
    (by dsimp only [D]; positivity) (by dsimp only [S]; positivity) hq cap old' left right
    (by intro s hs z hz; simpa only [pow_zero,one_mul] using unit s hs z hz)
  obtain ⟨n,fund,tfee,sfee,radius,rateN⟩ := sche
  have all := one n (fun i hi => ⟨f0.trans (fund i hi).1,(fund i hi).2⟩)
  have mass := all t ⟨by dsimp only [D]; linarith only [tfee,ht.1],ht.2⟩ x
    (by dsimp only [S]; linarith only [sfee,hx])
  have knp : 0<kN n := mul_pos (pow_pos dp _) kp
  have rnp := div_pos rp knp
  have physical : Y+p*(t-epoch)=x+(p+q)*(t-epoch) := by dsimp only [Y]; ring
  have normalized := finite_HL_reentry_orbit_mass φ hφ (p+q) epoch t x (r/kN n) 0 0 (BN n) rnp
  simp only [zero_sub,zero_add,mul_zero,add_zero] at normalized
  rw [←physical] at normalized
  have dt0 : 0≤b-t := by linarith only [ht.2]
  have dtime : |t-b|≤D := abs_le.mpr ⟨by dsimp only [D]; nlinarith only [ht.1,mul_pos hp sp],by dsimp only [D]; nlinarith only [ht.2,mul_pos hp sp]⟩
  have loc : |Y-x₀|≤S+M*D := by
    rw [show Y-x₀=(x-X)+q*(t-b) by dsimp only [X,Y]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (by dsimp only [S,X]; nlinarith only [hx,mul_pos (mul_pos hp Mp) sp]) (mul_le_mul hq dtime (abs_nonneg _) Mp.le)
  have root : r≤h*M := by
    have rscale : r^4*M=r := by dsimp only [M]; field_simp [rp.ne']
    have vj : 1≤V^j := Real.one_le_rpow hV (by linarith only [hj,hk])
    have eq : h*M=r*V^j := by calc
      _ = (r^4*M)*V^j := by dsimp only [h]; ring
      _ = _ := by rw [rscale]
    rw [eq]; exact le_mul_of_one_le_right rp.le vj
  have ht' : t∈Icc a b := ⟨by dsimp only [D] at old'; nlinarith only [ht.1,old',mul_pos hp sp],ht.2⟩
  have left' : u≤Y-r := by nlinarith only [inside.1,(abs_le.mp loc).1,span,root,mul_pos hp Mp]
  have right' : Y+r≤v := by nlinarith only [inside.2,(abs_le.mp loc).2,span,root,mul_pos hp Mp]
  have cub := point φ hφ p q epoch a b u v Y t r (kN n) (BN n) rp r1 past ht' left' right' knp radius hq cap (normalized.le.trans mass)
  have vel : physicalKSGalileanVelocity φ hφ p epoch t Y-q=physicalKSGalileanVelocity φ hφ (p+q) epoch t x := by
    dsimp only [physicalKSGalileanVelocity]; rw [physical]; ring
  rw [vel,abs_mul,abs_of_pos (pow_pos rp _)] at cub
  exact finite_HL_reentry_point_rate Zp (zero_lt_one.trans_le H1) lpw knp
    (mul_nonneg (pow_nonneg rp.le _) (abs_nonneg _)) rateN cub
end KS.Stability
