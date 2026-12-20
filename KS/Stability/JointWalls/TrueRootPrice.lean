import KS.Stability.JointWalls.RegularRootPrice
import KS.Stability.JointWalls.RootShortWindow
import KS.Stability.JointWalls.RootReentryLayer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem JointWallRootGridPrice.mono {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a R K Z : ℝ} {H : ℝ≥0} (root : JointWallRootGridPrice φ hφ a H R K) (le : K≤Z) :
    JointWallRootGridPrice φ hφ a H R Z := by
  obtain ⟨n,j,T,d,U,st,en,t,wall,price⟩:=root
  exact ⟨n,j,T,d,U,st,en,t,wall,price.trans le⟩

set_option maxHeartbeats 1500000 in
/-- Uniform root pricing over every horizon and radius. The root layer,
age-length entrance, true protected past, uniform clock, and cutoff
remainders have been constructed. The remaining receiver is needed only
on full canonical cells belonging to that same genuine root layer. -/
theorem joint_wall_true_root_price (A σ d α κ ct r : ℝ)
    (hA : 0≤A) (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0<ct) (hr : 0≤r) :
    ∃ B Γ : ℝ,0≤B ∧ 0≤Γ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (a : ℝ) (H : ℝ≥0) (R final M : ℝ),
    let age:=M^d
    let rr:=M^(-(1/3:ℝ))
    let entry:=a+(age+4)
    let h:=ct*M^(d-κ)
    0<a → 0<R → H.val≤final → 1≤M → M≤A*(1+Real.log (2+final))^σ →
    (∀ s∈Icc a (a+H.val),∀ x,|physicalKSHeightSlope φ hφ s x|≤M) →
    (∀ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=0 → j.epoch=0 → j.age=age → j.θ=M^(-2/3-α) → (j.L:ℝ)=M →
      (∀ s∈Ioo entry (a+H.val),∀ x∈Icc (-3*R) (3*R),(s,x)∈P.domain 0 0) →
      (∀ t∈Icc entry (a+H.val),∀ x,ProtectedActualFootPast φ hφ 0 t x M) →
      (∀ t∈Icc entry (a+H.val),∀ x∈Icc (-3*R) (3*R),
        0<t-age-4*rr^4 ∧ j.a≤t-age-4*rr^4 ∧ t≤j.b ∧
        x∈Ioo (j.u+8*age*M) (j.v-8*age*M) ∧
        ∀ s∈Icc (t-age-4*rr^4) t,∀ z∈Icc (j.u-8*rr) (j.v+8*rr),
          |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤M) →
      let weight:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1=>j) s) (-3*R) (6*R)
      ∀ (s : ℝ) (T : ℝ≥0) (der : ℝ) (U : CanonicalWallCell φ hφ s T der),
        entry≤s → s+T.val≤a+H.val → T.val=h → U.l= -3*R → U.d=6*R → U.v=0 → U.e=0 →
        ‖jointWallConjugatedFlow (weight s) (weight (s+T.val)) U.S‖≤Real.exp (r*T.val)) →
    JointWallRootGridPrice φ hφ a H R (Real.exp (B+Γ*final)) := by
  obtain ⟨B,Γ,hB,hΓ,long⟩ := joint_wall_regular_root_price A σ d α κ ct r 5 hA hd hα hκ hct hr (by norm_num)
  obtain ⟨J,hJ,pay⟩ := one_off_polylog_amplitude A σ (d+10/3) hA (by linarith only [hd])
  let K:=(129/2:ℝ)*5*J
  have Kpos : 0≤K := by dsimp only [K];positivity
  refine ⟨max B K,max Γ K,hB.trans (le_max_left ..),hΓ.trans (le_max_left ..),?_⟩
  intro φ hφ a H R final M age rr entry h ha hR ht hM poly slope full
  have elapsed := H.property.trans ht
  have vp := zero_lt_one.trans_le hM
  have high : 1≤M^(d+2) := Real.one_le_rpow hM (by linarith only [hd])
  have agecomp : age≤M^(d+2) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have ep : 0≤age+4 := by have H : 0≤age:=Real.rpow_nonneg vp.le _;linarith
  have budget : age+4≤5*M^(d+2) := by linarith only [high,agecomp]
  by_cases short : H.val≤age+4
  · have S := joint_wall_root_short_window (φ:=φ) (hφ:=hφ) (H:=H) (d:=d) (J:=5) (u:=0) ha hR hM (by norm_num)
      (fun t tt x _=>by simpa only [sub_zero] using slope t tt x) (short.trans budget)
    apply S.mono (Real.exp_le_exp.mpr ?_)
    have bound := mul_le_mul_of_nonneg_left (pay final M elapsed vp.le poly) (by norm_num : (0:ℝ)≤129/2*5)
    have add := add_le_add (le_max_right B K) (mul_le_mul_of_nonneg_right (le_max_right Γ K) elapsed)
    dsimp only [K] at add ⊢
    nlinarith only [bound,add]
  · have eh := (lt_of_not_ge short).le
    have pe : entry≤a+H.val := add_le_add (le_refl a) eh
    have rad : rr≤1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
    have rp : 0≤rr := Real.rpow_nonneg vp.le _
    have tail : a≤entry-age-4*rr^4 := by dsimp only [entry];linarith only [pow_le_one₀ rp rad (n:=4)]
    obtain ⟨j,P,js,je,jh,jθ,jv,domain,past,buffer⟩:=joint_wall_root_reentry_layer φ hφ entry (a+H.val) R M d α pe hR hM
      (ha.trans_le tail) (fun s hs=>slope s ⟨tail.trans hs.1,hs.2⟩)
    have L:=long a H R final M (age+4) j ha hR ht hM poly ep eh budget
      (by rw [jθ];congr 1;ring) jh.le jv.le (fun s hs x _=>slope s hs x) (full j P js je jh jθ jv domain past buffer)
    exact L.mono (Real.exp_le_exp.mpr (add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_left ..) elapsed)))
end KS.Stability