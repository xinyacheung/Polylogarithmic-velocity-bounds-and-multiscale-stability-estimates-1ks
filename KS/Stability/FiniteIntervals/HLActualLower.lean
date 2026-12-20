import KS.Stability.FiniteIntervals.HLActualContactExcluded
import KS.Stability.FiniteIntervals.HLPreselectTemperature
import KS.Stability.FiniteIntervals.HLPreselectBarrier
import KS.Stability.FiniteIntervals.HLActualLockedGibbs
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform two-time finite-birth lower comparison for the true slow KS height.
The temperature and cap amplitudes are chosen before the physical solution. -/
theorem finite_HL_actual_lower (E R : ℝ) (hE : 0≤E) (hR : 4≤R) (ER : E≤R) :
    ∃ K Z : ℝ, 1≤K ∧ 1≤Z ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h x : ℝ}, 1≤L → r^2≤1 → a<b → b-a≤2 →
    x∈Ioo (l+2*(b-a)) (h-2*(b-a)) →
    (∀ s∈Icc a b,0<epoch+r^4*(L*s)) →
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let e := fun s z => -ν*iteratedDeriv 3 (U s) z-η*deriv (U s) z
    let temp := K/L
    let A := Real.sqrt (Z*temp*(1+Real.log L))
    let B := 256*temp*η^2/ν
    (∀ s∈Icc a b,∀ z∈Icc l h, |U s z|≤1 ∧ |e s z|≤E ∧ |deriv (U s) z/L|≤R ∧
        |iteratedDeriv 2 (U s) z/L^2|≤R ∧ |iteratedDeriv 3 (U s) z/L^3|≤R) →
    finiteProtectedHLValue (F a) l h (b-a) x-F b x≤4*A*Real.sqrt (b-a)+(A+B)*(b-a) := by
  let C := 8+2*E
  let δ := 1/(8192*(1+E))
  let c := 4*Real.exp (-(5+2*E))
  have cp : 0<C := by dsimp [C]; positivity
  have dp : 0<δ := by dsimp [δ]; positivity
  have mp : 0<c := by dsimp [c]; positivity
  obtain ⟨K,hK,scales⟩ := finite_HL_preselect_temperature R
  obtain ⟨H,hH,excluded⟩ := finite_HL_actual_contact_excluded E R c hE hR mp
  obtain ⟨Z,hZ,pay⟩ := finite_HL_preselect_barrier cp dp hH hE
  let Z₀ := Z+C*(1+E)/δ+E^2+1
  have fee : 0≤C*(1+E)/δ := by positivity
  have zbig : Z≤Z₀ := by dsimp only [Z₀]; nlinarith only [fee,sq_nonneg E]
  have pre : C*(1+E)/δ≤Z₀ := by dsimp only [Z₀]; nlinarith only [hZ,sq_nonneg E]
  have ez : E^2+1≤Z₀ := by dsimp only [Z₀]; linarith
  refine ⟨K,Z₀,hK,hZ.trans zbig,?_⟩
  intro φ hφ p epoch x₀ r L a b l h x hL hr hab short hx htime F U ν η e temp A B data
  have lp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ⟨hp,lo,cost,mc,vis⟩ := scales hL hr
  change 0<temp at hp
  have logpos : 0≤Real.log L := Real.log_nonneg hL
  have zz : 0<Z₀ := by linarith
  have arg : 0<Z₀*temp*(1+Real.log L) := by positivity
  have sq : A^2=Z₀*temp*(1+Real.log L) := Real.sq_sqrt arg.le
  have Ap : 0<A := Real.sqrt_pos.mpr arg
  have hB : 0≤B := by dsimp only [B,ν]; positivity
  have base : Z₀*temp≤A^2 := by nlinarith only [sq,mul_nonneg (mul_nonneg zz.le hp.le) logpos]
  have cap s (hs : s∈Icc a b) z (hz : z∈Icc l h) := And.intro (data s hs z hz).1 (data s hs z hz).2.1
  by_contra! fail
  have bad : F b x-finiteProtectedHLValue (F a) l h (b-a) x+4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0 := by linarith
  have hi : temp≤1 := by
    by_contra! high
    obtain ⟨t,ht,y,hy,_,de,_,_⟩ := finite_HL_actual_contact_support φ hφ lp zero_le_one hE hab Ap hB
      htime (by simpa only [mul_one] using hx) cap bad
    have extra : 0≤A/Real.sqrt (t-a)+A/Real.sqrt (b-t) := by positivity
    have T := mul_le_mul_of_nonneg_left high.le zz.le
    have AE : A≤E := by linarith only [extra,de,hB]
    nlinarith only [sq_le_sq' (show -E≤A by linarith) AE,T,ez,base]
  have bud : temp*C*(1+E)≤δ*A^2 := by
    have T := (mul_le_mul_of_nonneg_right pre hp.le).trans base
    rw [show (C*(1+E)/δ)*temp=(temp*C*(1+E))/δ by ring] at T
    linarith only [(div_le_iff₀ dp).mp T]
  have tiny : 3*δ*E≤1 := by
    dsimp only [δ]; rw [show 3*(1/(8192*(1+E)))*E=(3*E)/(8192*(1+E)) by ring]
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  obtain ⟨t,ht,y,hy,ed,tw,rw₀,tbox,xbox,mass,ringDrop⟩ := finite_HL_actual_locked_gibbs φ hφ lp hE hab Ap hB htime hx dp hp tiny bud cap bad
  let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
  let ρ := min (t-a) (b-t)/C
  let w := δ*D*ρ
  have de : D≤E := by
    change D= -e t y at ed
    rw [ed]; exact (neg_le_abs _).trans (cap t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)).2
  have extra : 0≤A/Real.sqrt (t-a)+A/Real.sqrt (b-t) := by positivity
  have AD : A≤D := by dsimp only [D]; linarith
  have hD : 0<D := Ap.trans_le AD
  have sc := finite_HL_contact_scale (M:=1) ht Ap hB de
  norm_num at sc
  change 0<ρ ∧ 4*ρ≤t-a ∧ 4*ρ≤b-t ∧ _ ∧ A^2/C≤D^2*ρ at sc
  obtain ⟨rp,left,right,_,low⟩ := sc
  have wp : 0<w := by dsimp only [w]; positivity
  change 3*w≤ρ at rw₀
  have w₁ : w≤1 := by linarith only [left,right,rw₀,short]
  have narrow : 6*w/ρ≤D/512 := by
    have H₀ : δ≤1/3072 := by dsimp only [δ]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
    have T := mul_le_mul_of_nonneg_right H₀ hD.le
    rw [show 6*w/ρ=6*(δ*D) by dsimp only [w]; field_simp [rp.ne']]; linarith only [T]
  obtain ⟨_,curv,floor,small,mean⟩ := pay hp hi lo hL rp hD AD Ap.le
    (by linarith only [(div_le_iff₀ cp).mp low])
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right zbig hp.le) (by positivity : 0≤1+Real.log L)).trans_eq sq.symm)
  have time s (hs : s∈Icc (t-3*w) (t+3*w)) := htime s (Ioo_subset_Icc_self (tbox hs))
  have cp₀ s (hs : s∈Icc (t-3*w) (t+3*w)) z (hz : z∈Icc (y-3*w) (y+3*w)) := cap s (Ioo_subset_Icc_self (tbox hs)) z (Ioo_subset_Icc_self (xbox hz))
  have mb := (cap t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)).1
  let m₀ := U t y
  let ψ := hLCapTest (F t y) t y (-(m₀^2/2)-D) m₀ ρ
  let W := finiteProtectedHLGibbsWeight ψ F (hLCut t y w) temp
  have cW := (finite_HL_cap_weight_regularity (q:= -(m₀^2/2)-D) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ lp zero_le_one hE wp time cp₀).1
  have mass' := (finite_HL_rectangle_integrals (show t-3*w≤t+3*w by linarith) (show y-3*w≤y+3*w by linarith) W cW).2.2.2
  apply excluded φ hφ hL hr hp lo hi wp w₁ rp mb hD (de.trans ER) narrow curv small mean time cp₀
  · rw [mass']; change (4*Real.exp (-(5+2*E)))*temp^2≤_
    linarith only [mass]
  · exact floor
  · exact ringDrop
  · intro z hz
    exact (data z.1 (Ioo_subset_Icc_self (tbox hz.1)) z.2 (Ioo_subset_Icc_self (xbox hz.2))).2.2
  · exact cost
  · exact mc
  · exact vis
  · have BD : B≤D := by dsimp only [D]; linarith
    change temp*η^2/(4*(1/16 : ℝ)*ν)≤D/64
    dsimp only [B] at BD
    convert (div_le_div_of_nonneg_right BD (by norm_num : (0:ℝ)≤64)) using 1; ring
end KS.Stability

