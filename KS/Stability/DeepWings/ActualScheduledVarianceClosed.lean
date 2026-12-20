import KS.Stability.DeepWings.ActualScheduledWingVariance
import KS.Stability.DeepWings.ActualClosedPlatform
import KS.Stability.DeepWings.ActualVarianceClosedEnd

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The actual start-to-stop estimate on an entire scheduled window.
No later background is used. Every interior prefix uses the
same real anchor value and the same cutoff on its own time domain. -/
theorem PhysicalFiniteHeightLayer.wing_actual_scheduled_variance_closed {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b rad sign E K L R s : ℝ} (ap : 0<j.a)
    (Jp : 0<j.L) (ab : a≤b) (lo : j.a<a) (hi : b≤j.b) (past : s≤a)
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
      (∀ t∈Icc a b,m t=p t (z t+sign*rad) ∧ |m t|≤V) ∧
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*(U t x-m t)^2)≤
        4*(D*(4*W))+(b-a)*(4*((V+j.L)*(S₁+S₃)+(E+S^2/2)*(4*W)+
          D*(j.L+j.L)*S₁)+2*S^2*(4*W)) := by
  intro V h ρ W c d Z H U p S ζ S₁ S₃ D cap source
  have hp : 0<h := j.hAge
  have vp : 0<V := Jp
  have hpv := mul_pos hp vp
  have radp : 0<rad := by nlinarith only [hpv,width]
  have sg : sign=1 ∨ sign= -1 := by
    by_cases nn : 0≤sign
    · exact Or.inl (by rwa [abs_of_nonneg nn] at hs)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge nn)] at hs; linarith)
  have ww (t : ℝ) (ht : t∈Icc a b) :=
    actual_deep_wing_short_macro_walls (z:=z t) hp vp (show 32*h*V≤rad by nlinarith only [width,hpv])
      (sub_nonneg.mpr (past.trans ht.1)) (bounds t ht).1 (bounds t ht).2.1
      (bounds t ht).2.2.1 (bounds t ht).2.2.2
  have wall := ww a ⟨le_rfl,ab⟩
  have cd : c≤d := wall.1
  let anchor := fun t=>Z t+sign*rad
  have z_cont : Continuous Z :=
    zL.continuousOn.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h:=ab)))
      (fun t=>(projIcc a b ab t).property)
  have ZZ (t : ℝ) (ht : t∈Icc a b) : Z t=z t := by
    dsimp only [Z]
    rw [projIcc_of_mem ab ht]
  have anchorM : Measurable anchor := z_cont.measurable.add measurable_const
  have anc (t : ℝ) (ht : t∈Icc a b) : anchor t∈Icc c d := by
    apply Ioo_subset_Icc_self ((ww t ht).2.1 ?_)
    change z t-(5/2)*rad-h*V≤anchor t ∧ anchor t≤z t+(5/2)*rad+h*V
    dsimp only [anchor]
    rw [ZZ t ht]
    rcases sg with ss|ss <;> rw [ss] <;> constructor <;> nlinarith only [hpv,radp]
  obtain ⟨m,mm,mb⟩ := j.wing_actual_closed_platform ap lo.le hi Jp wall.2.2.1 anchor anchorM anc
  have p_anchor (t : ℝ) (ht : t∈Icc a b) : m t=p t (z t+sign*rad) := by
    simpa only [anchor,ZZ t ht] using (mb t ht).1
  let A := 4*(D*(4*W))
  let B := 4*((V+j.L)*(S₁+S₃)+(E+S^2/2)*(4*W)+D*(j.L+j.L)*S₁)+2*S^2*(4*W)
  have rho : 0<ρ := by dsimp only [ρ]; positivity
  have Wp : 0<W := by dsimp only [W]; positivity
  have sep : 2*ρ≤W := by dsimp only [ρ,W]; nlinarith only [width,hpv]
  have ζC : Continuous ζ :=
    (deepWingAsymmetricCutoff_fields rho Wp sep).1.continuous.comp
      (continuous_const.mul (continuous_snd.sub (z_cont.comp continuous_fst)))
  refine ⟨m,mm,fun t ht=>⟨p_anchor t ht,(mb t ht).2⟩,?_⟩
  change _≤A+(b-a)*B
  apply j.wing_actual_variance_at_closed_end ap lo.le hi ab cd vp.le
    (by dsimp only [A,D,S]; positivity) m mm (fun t ht=>(mb t ht).2)
    (fun t x=>ζ (t,x)) ζC.continuousOn
  intro τ hτ
  have aτ : a≤τ := hτ.1
  have bτ : Icc a τ⊆Icc a b := Icc_subset_Icc le_rfl hτ.2.le
  let Zτ := fun t=>z (projIcc a τ aτ t)
  let ζτ := fun w : ℝ×ℝ=>deepWingAsymmetricCutoff ρ W (sign*(w.2-Zτ w.1))
  obtain ⟨mτ,_,qτ,pay⟩ := j.wing_actual_scheduled_variance ap Jp aτ lo (hτ.2.trans_le hi)
    past width hs Ep z (zL.mono bτ) (fun t ht=>bounds t (bτ ht)) (fun t ht=>osc t (bτ ht))
    slope (fun t ht=>cap t (bτ ht)) (fun t ht=>source t (bτ ht))
  change (∫ t in a..τ,∫ x in c..d,ζτ (t,x)*(U t x-mτ t)^2)≤A+(τ-a)*B at pay
  convert pay using 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le aτ] at ht
  have eq : m t=mτ t := (p_anchor t (bτ ht)).trans (qτ t ht).symm
  have z_eq : Z t=Zτ t := by
    rw [ZZ t (bτ ht)]
    dsimp only [Zτ]
    rw [projIcc_of_mem aτ ht]
  simp only [ζ,ζτ,eq,z_eq,U]


end KS.Stability