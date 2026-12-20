import KS.Stability.DeepWings.ActualAsymmetricVariance
import KS.Stability.DeepWings.ActualScheduledShortSlope
import KS.Stability.DeepWings.ActualShortMacroWalls

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- On one real scheduled isolation window, pay the true moving
variance of the chosen wing. In particular its two feet, the
platform oscillation and the background flow use the same short-age
envelope. The marker may pass through weak half-jumps in this window. -/
theorem PhysicalFiniteHeightLayer.wing_actual_scheduled_variance {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b rad sign E K L R s : ℝ} (ap : 0<j.a)
    (Jp : 0<j.L) (ab : a≤b) (lo : j.a<a) (hi : b<j.b) (past : s≤a)
    (width : 40*j.age*(j.L:ℝ)≤rad) (hs : |sign|=1) (Ep : 0≤E)
    (z : ℝ→ℝ) (zL : LipschitzOnWith j.L z (Icc a b))
    (bounds : ∀ t∈Icc a b,
      j.u+(5*j.age+(t-s))*j.L<L-j.L*(t-s) ∧ R+j.L*(t-s)<j.v-(5*j.age+(t-s))*j.L ∧
      L≤z t-4*rad-2*j.age*j.L-j.L*(t-s) ∧ z t+4*rad+2*j.age*j.L+j.L*(t-s)≤R)
    (osc : ∀ t∈Icc a b,MacroFlankRealWingOscillation j t (z t) j.L j.age rad)
    (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let V : ℝ := j.L
    let h := j.age
    let ρ := 8*h*V
    let W := 3*rad/5
    let c := j.u+9*h*V
    let d := j.v-9*h*V
    let Z := fun t=>z (projIcc a b ab t)
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let p := fun t => deriv (twoFootEnvelopeIn (H t) h j.u j.v)
    let S := 2*V^(1-1/24000:ℝ)
    let ζ := fun w : ℝ×ℝ=>deepWingAsymmetricCutoff ρ W (sign*(w.2-Z w.1))
    let S₁ := (ρ*(ρ⁻¹)^1+(W/4)*((W/4)⁻¹)^1)*(∫ x, |iteratedDeriv 1 Real.smoothTransition x|)
    let S₃ := (ρ*(ρ⁻¹)^3+(W/4)*((W/4)⁻¹)^3)*(∫ x, |iteratedDeriv 3 Real.smoothTransition x|)
    let D := 2*h*S*(V+j.L)
    (∀ t∈Icc a b,∀ x∈Icc j.u j.v,|U t x|≤V) →
    (∀ t∈Icc a b,∀ y∈Ioo (j.u+4*h*V) (j.v-4*h*V),
      (∃ w,∀ x∈Icc j.u j.v,H t y+w*(x-y)-(x-y)^2/(2*h)≤H t x) →
      |j.ownLinearError (t,y)|≤E) →
    ∃ m : ℝ→ℝ, Measurable m ∧
      (∀ t∈Icc a b,m t=p t (z t+sign*rad)) ∧
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*(U t x-m t)^2)≤
        4*(D*(4*W))+(b-a)*(4*((V+j.L)*(S₁+S₃)+(E+S^2/2)*(4*W)+
          D*(j.L+j.L)*S₁)+2*S^2*(4*W)) := by
  intro V h ρ W c d Z H U p S ζ S₁ S₃ D cap source
  have hp : 0<h := j.hAge
  have vp : 0<V := Jp
  have hpv := mul_pos hp vp
  have ZL : LipschitzWith j.L Z := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (zL.dist_le_mul (projIcc a b ab x) (projIcc a b ab x).property
      (projIcc a b ab y) (projIcc a b ab y).property).trans
      (mul_le_mul_of_nonneg_left ((LipschitzWith.projIcc ab).dist_le_mul x y |>.trans_eq (one_mul _))
        j.L.coe_nonneg)
  have ZZ (t : ℝ) (ht : t∈Icc a b) : Z t=z t := by
    dsimp only [Z]
    rw [projIcc_of_mem ab ht]
  have s_cases : sign=1 ∨ sign= -1 := by
    by_cases sg : 0≤sign
    · exact Or.inl (by rwa [abs_of_nonneg sg] at hs)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge sg)] at hs; linarith)
  let left := fun t=>if sign=1 then Z t+2*h*V else Z t-(5/2)*rad
  let right := fun t=>if sign=1 then Z t+(5/2)*rad else Z t-2*h*V
  let anchor := fun t=>Z t+sign*rad
  have anchorM : Measurable anchor := ZL.continuous.measurable.add measurable_const
  have gg (t : ℝ) (ht : t∈Icc a b) :=
    actual_deep_wing_asymmetric_short_buffers (z:=z t) hp vp (show 40*h*V≤rad from width)
      (sub_nonneg.mpr (past.trans ht.1)) (bounds t ht).1 (bounds t ht).2.1
      (by linarith only [(bounds t ht).2.2.1,show 0≤rad by nlinarith only [hpv,width]])
      (by linarith only [(bounds t ht).2.2.2,show 0≤rad by nlinarith only [hpv,width]])
  have ww (t : ℝ) (ht : t∈Icc a b) :=
    actual_deep_wing_short_macro_walls (z:=z t) hp vp (show 32*h*V≤rad by nlinarith only [width,hpv])
      (sub_nonneg.mpr (past.trans ht.1)) (bounds t ht).1 (bounds t ht).2.1
      (bounds t ht).2.2.1 (bounds t ht).2.2.2
  have ah : a∈Icc a b := ⟨le_rfl,ab⟩
  have Wall := ww a ah
  have ρp : 0<ρ := (gg a ah).1
  have Wp : 0<W := (gg a ah).2.1
  have sep : 2*ρ≤W := (gg a ah).2.2.1
  have radp : 0<rad := by nlinarith only [hpv,width]
  have p_mem (t : ℝ) (ht : t∈Icc a b) :
      (left t,right t)∈({(z t+2*h*V,z t+(5/2)*rad),(z t-(5/2)*rad,z t-2*h*V)} : Set (ℝ×ℝ)) := by
    rcases s_cases with ss|ss
    · simp [left,right,ss,ZZ t ht]
    · have ns : sign≠1 := by rw [ss]; norm_num
      simp [left,right,ns,ZZ t ht]
  have wing (t : ℝ) (ht : t∈Icc a b) : Icc (left t) (right t)⊆Ioo c d := by
    intro x hx
    apply (ww t ht).2.1
    rcases s_cases with ss|ss
    · simp only [left,right,ss,ite_true,ZZ t ht] at hx
      exact ⟨by linarith only [hx.1,hpv,radp],by linarith only [hx.2,hpv]⟩
    · have ns : sign≠1 := by rw [ss]; norm_num
      simp only [left,right,ns,ite_false,ZZ t ht] at hx
      exact ⟨by linarith only [hx.1,hpv],by linarith only [hx.2,hpv,radp]⟩
  have within (t : ℝ) (ht : t∈Icc a b) : anchor t∈Icc (left t) (right t) := by
    rcases s_cases with ss|ss
    · simp only [anchor,left,right,ss,ite_true,one_mul,mem_Icc]
      exact ⟨by nlinarith only [width,hpv],by linarith only [radp]⟩
    · simp only [anchor,left,right,ss,show (-1:ℝ)≠1 by norm_num,ite_false,neg_one_mul,mem_Icc]
      exact ⟨by linarith only [radp],by nlinarith only [width,hpv]⟩
  have footprint (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : sign*(x-Z t)∈Icc ρ (4*W))
      (y : ℝ) (hy : |y-x|≤4*h*V) : y∈Icc (left t) (right t) := by
    have gg₀ := (gg t ht).2.2.2.2.2.2
    rcases s_cases with ss|ss
    · have X : x∈Icc (z t+ρ) (z t+4*W) := by
        rw [ss,one_mul,ZZ t ht] at hx
        exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      simpa only [left,right,ss,ite_true,ZZ t ht] using gg₀.1 x X y hy
    · have X : x∈Icc (z t-4*W) (z t-ρ) := by
        rw [ss,neg_one_mul,ZZ t ht] at hx
        exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
      simpa only [left,right,ss,show (-1:ℝ)≠1 by norm_num,ite_false,ZZ t ht] using gg₀.2 x X y hy
  have guard (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : sign*(x-Z t)∈Icc ρ (4*W)) :
      x∈Ioo c d :=
    wing t ht (footprint t ht x hx x (by rw [sub_self,abs_zero]; positivity))
  have small (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc (left t) (right t)) :
      |p t x-p t (anchor t)|≤S := by
    have p0 := actual_deep_wing_scheduled_short_slope j (ap.trans (lo.trans_le ht.1)) hp vp
      (cap t ht) (osc t ht) (left t,right t) (p_mem t ht)
      (fun x hx=>Wall.2.2.1 (Ioo_subset_Icc_self (wing t ht hx)))
    exact p0 x hx (anchor t) (within t ht)
  obtain ⟨m,mm,eq,pay⟩:=j.wing_actual_asymmetric_variance ap Jp ab Wall.1 lo hi ρp Wp sep hs
    vp.le (by dsimp only [S]; positivity) Ep Z j.L ZL Wall.2.2.1 Wall.2.2.2
    slope left right anchor anchorM (fun t ht=>fun x hx=>Ioo_subset_Icc_self (wing t ht hx))
    within guard footprint (fun t ht x hx=>cap t ht x
      (Ioo_subset_Icc_self (by
        have h := Wall.2.2.1 hx
        exact ⟨by nlinarith only [h.1,hpv],by nlinarith only [h.2,hpv]⟩))) small source
  exact ⟨m,mm,fun t ht=>by simpa only [anchor,ZZ t ht] using eq t ht,pay⟩

end KS.Stability
