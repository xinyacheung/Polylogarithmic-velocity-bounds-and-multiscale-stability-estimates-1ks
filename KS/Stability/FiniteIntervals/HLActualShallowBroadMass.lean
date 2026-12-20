import KS.Stability.FiniteIntervals.HLClippedPhysicalSlab
import KS.Stability.FiniteIntervals.HLFirstUnitProtectedSlab
import KS.Stability.FiniteIntervals.HLClippedBroadGuard
import KS.Stability.FiniteIntervals.HLClippedEventual
import KS.Stability.FiniteIntervals.HLFirstSixthScales
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform first natural input on an original-scale physical moving tube.
The untouched fractions hσ/8 and hMσ/8 are available for later contractions
at varying terminal times and centers while retaining one common slope. -/
theorem finite_HL_actual_shallow_broad_mass {κ j : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ K Aseed : ℝ, 1≤K ∧ 1≤Aseed ∧ ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let L := V^(κ/20)
      let k := K*L^(1/6:ℝ)
      let rad := k*L/2
      let rs := r/k
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ : ℝ),
      a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*V^(-κ) →
      ∃ q : ℝ, |q|≤M ∧
        let σ := V^(-κ)
        let Dtime := h*σ/(8*rs^4)
        let S := h*M*σ/(8*rs)
        let U := physicalKSNormalizedVelocity φ hφ (p+q) b (x₀+p*(b-epoch)) rs
        ∀ t∈Icc (-Dtime) 0,∀ z∈Icc (-S) S,
          (∫ y in z-rad..z+rad,(U t y)^2)≤1 ∧ |U t z|≤Aseed ∧ |iteratedDeriv 2 (U t) z|≤Aseed := by
  obtain ⟨A,B,C,J,D,N,hA,hB,hC,hJ,hD,hN,rule⟩ := finite_HL_clipped_physical_slab
  obtain ⟨Aseed,hAs,seed⟩ := finite_HL_first_unit_protected_slab
  let amp := max A (5+4*B)
  let P := 20^(6/25:ℝ)*(5*amp+1+(3*j/Real.log 2)*(1+2*amp))+(16*j/(κ*Real.log 2))*(1+2*A)*20^(6/25:ℝ)
  let E := (1+8*A+2*C)/(1-((2:ℝ)^((4:ℝ)⁻¹))⁻¹)
  let heightCost := max 2 (2*max E P)*20^(19/25:ℝ)
  let B₀ := 16*(6*max heightCost D+2*(rayKernelCost 3+rayKernelCost 1))
  let raw := 32*N*(2*B₀+12*(16*J)^2)
  let K := max 1 raw
  have K1 : 1≤K := le_max_left ..
  have j0 : 0≤j := by linarith only [hk,hj]
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ap : 0≤amp := (zero_le_one.trans hA).trans (le_max_left ..)
  have Pp : 0≤P := by dsimp only [P]; positivity
  refine ⟨K,Aseed,K1,hAs,?_⟩
  have large := finite_HL_clipped_eventual (A:=100) (C:=10) (by norm_num) (by norm_num) K1 hk hk₁ hj (R:=0) le_rfl
  filter_upwards [large] with V ev
  intro r h M L k rad rs φ hφ p epoch a b u v x₀ oldtime past inside cap H shallow
  obtain ⟨hV,L1,_,rad1,wide,quarter,collar,width,anti,antiB⟩ := ev
  have k1 : 1≤k := one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow L1 (by norm_num))
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have hp : 0<h := mul_pos (pow_pos rp _) (Real.rpow_pos_of_pos vp _)
  have mp : 0<M := inv_pos.mpr (pow_pos rp _)
  have r1 : r≤1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by norm_num)
  have uv : u≤v := by nlinarith only [inside.1,inside.2,mul_pos hp mp]
  obtain ⟨q,hq,row⟩ := rule φ hφ p epoch a b u v x₀ h r (by linarith only [oldtime,hp]) uv hp rp r1 past inside cap
  refine ⟨q,hq,?_⟩
  intro σ Dtime S U
  let Q := r*V^(j-κ/4)
  have eqQ : Q/r=V^(j-κ/4) := by dsimp only [Q]; field_simp
  have eqh : h/r^4=V^j := by dsimp only [h]; field_simp
  have eqr : r^2=V^(-(2/3:ℝ)) := by dsimp only [r]; rw [←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le]; norm_num
  have rat : 1≤Q/r := by rw [eqQ]; exact Real.one_le_rpow hV (by linarith only [hj,hk])
  have Pbig : 100≤10*(21+Real.log (2+100+K))+20 := by
    have := Real.log_nonneg (by linarith only [K1] : (1:ℝ)≤2+100+K); linarith
  have Lpow : L≤L^(11/10:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)≤11/10)
  have pay : 100*L≤V^(j-κ) := (mul_le_mul Pbig Lpow (zero_le_one.trans L1) (by linarith only [Pbig])).trans collar
  have sp : 0<rs := div_pos rp (zero_lt_one.trans_le k1)
  have sr : rs≤r := (div_le_iff₀ (zero_lt_one.trans_le k1)).mpr (le_mul_of_one_le_right rp.le k1)
  have guards := finite_HL_clipped_broad_guard hV hk hk₁ j0 rp hp sp eqr eqh eqQ oldtime inside quarter pay
  obtain ⟨old,last,tube,wl,wr,left,right⟩ := guards
  have wd : 2*r*(20*L)≤Q := by
    change 40*L≤V^(j-κ/4) at width
    dsimp only [Q]; nlinarith only [mul_le_mul_of_nonneg_left width rp.le]
  have funding := (finite_HL_first_sixth_scales L1 K1).2.1
  have cost : raw*L^(19/25:ℝ)≤k^5 := (mul_le_mul_of_nonneg_right (le_max_right 1 raw) (Real.rpow_nonneg (zero_le_one.trans L1) _)).trans funding
  have dpos : 0≤Dtime := by dsimp only [Dtime,σ]; positivity
  have mass := row V κ j Q b k Dtime S hV hk hk₁ j0 rat eqr eqh eqQ (zero_lt_one.trans_le k1) dpos L1 anti wd Pp cost shallow old le_rfl last tube wl wr left right
  have tp : 0<r^4*L := mul_pos (pow_pos rp _) (zero_lt_one.trans_le L1)
  have wp : 0<r*L := mul_pos rp (zero_lt_one.trans_le L1)
  have δp : 0<V^(-κ/8) := Real.rpow_pos_of_pos vp _
  have Qp : 0<Q := mul_pos rp (Real.rpow_pos_of_pos vp _)
  have old' : a≤b-rs^4*Dtime := by
    change a≤(b-2*(r^4*L))-rs^4*Dtime-r^3*Q/V^(-κ/8) at old
    linarith only [old,tp,div_nonneg (mul_nonneg (pow_nonneg rp.le 3) Qp.le) δp.le]
  have jets := seed φ hφ p q epoch a b u v x₀ b r rs Dtime S sp sr
    (by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le,r1]) past dpos hq cap old' le_rfl
    (by change u≤x₀-(rs*S+M*(rs^4*Dtime)+2*M*(r^4*L))-11*(r*L) at left; linarith only [left,wp,mul_nonneg mp.le tp.le])
    (by change x₀+(rs*S+M*(rs^4*Dtime)+2*M*(r^4*L))+11*(r*L)≤v at right; linarith only [right,wp,mul_nonneg mp.le tp.le])
  have center : x₀-q*(b-epoch)+(p+q)*(b-epoch)=x₀+p*(b-epoch) := by ring
  intro t ht z hz
  have m := mass t ht z hz
  have j' := jets t ht z hz
  rw [center] at m j'
  exact ⟨m,j'⟩
end KS.Stability
