import KS.Stability.Localization.DissipationBalance
open Set MeasureTheory Filter
namespace KS.Stability
/-- The genuine localized square-energy identity pays the weighted
dissipation by the incoming square mass and the square/cubic spacetime
masses. No old derivative cap or outer dissipation is used. -/
theorem local_dissipation_paid (J : ℕ → ℝ → ℝ → ℝ) (ν η a b H C : ℝ)
    (ab : a≤b) (nv : 0<ν) (n1 : ν≤1) (ep : 0≤η) (budget : η^2≤H*ν) (cp : 0≤C)
    (ck : ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |finiteHLEnergyCutoff i y|≤C)
    (cj : ∀ i≤4,ContinuousOn (Function.uncurry (J i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (dx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (J i t) (J (i+1) t y) y)
    (dt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => J 0 z y)
      (-(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y) t) :
    let K := finiteHLEnergyCutoff
    let u := J 0
    let d := J 2
    (ν/2)*(∫ t in a..b,∫ y in (-1:ℝ)..1,K 0 y*(d t y)^2)≤
      (C/2)*(∫ y in (-1:ℝ)..1,(u a y)^2)+
      (9216+H+C/2)*(∫ t in a..b,∫ y in (-1:ℝ)..1,(u t y)^2)+
      (C/3)*(∫ t in a..b,∫ y in (-1:ℝ)..1,|u t y|^3) := by
  intro K u d
  let box := Icc a b ×ˢ Icc (-1:ℝ) 1
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-1:ℝ) 1))
  let B := fun t y => -ν*K 0 y*(d t y)^2-(2*ν*K 2 y+η*K 0 y)*u t y*d t y+
      ν*K 4 y*(u t y)^2/2+K 1 y*(u t y)^3/3
  let D := fun t y => K 0 y*(d t y)^2
  let U := fun t y => (u t y)^2
  let V := fun t y => |u t y|^3
  let α := 9216+H+C/2
  let β := C/3
  have lh : (-1:ℝ)≤1 := by norm_num
  have Cj (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ×ℝ => J i z.1 z.2) box :=
    (cj i hi).congr (fun z _ => by cases z; rfl)
  have cut (i : ℕ) : ContinuousOn (fun z : ℝ×ℝ => K i z.2) box :=
    ((finite_HL_energy_cutoff_cont i).comp continuous_snd).continuousOn
  have C0 := Cj 0 (by decide)
  have C2 := Cj 2 (by decide)
  have CU : ContinuousOn (Function.uncurry U) box := C0.pow 2
  have CV : ContinuousOn (Function.uncurry V) box := C0.abs.pow 3
  have CD : ContinuousOn (Function.uncurry D) box := (cut 0).mul (C2.pow 2)
  have CB : ContinuousOn (Function.uncurry B) box := by
    have X := ((continuousOn_const (c:= -ν)).mul (cut 0)).mul (C2.pow 2)
    have Y := ((((continuousOn_const (c:=2*ν)).mul (cut 2)).add ((continuousOn_const (c:=η)).mul (cut 0))).mul C0).mul C2
    have Z := (((continuousOn_const (c:=ν)).mul (cut 4)).mul (C0.pow 2)).div_const 2
    exact (((X.sub Y).add Z).add (((cut 1).mul (C0.pow 3)).div_const 3))
  obtain ⟨IB,_,_,PB⟩ := finite_HL_rectangle_integrals ab lh B CB
  obtain ⟨ID,_,_,PD⟩ := finite_HL_rectangle_integrals ab lh D CD
  obtain ⟨IU,_,_,PU⟩ := finite_HL_rectangle_integrals ab lh U CU
  obtain ⟨IV,_,_,PV⟩ := finite_HL_rectangle_integrals ab lh V CV
  have A : ∀ᵐ z ∂μ, B z.1 z.2+(ν/2)*D z.1 z.2≤α*U z.1 z.2+β*V z.1 z.2 := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    apply (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    apply Eventually.of_forall
    intro z hz
    simpa only [B,D,U,V,α,β,mul_assoc] using local_dissipation_bulk_price (u:=u z.1 z.2) (d:=d z.1 z.2) ⟨hz.2.1.le,hz.2.2⟩ nv n1 ep budget cp (fun i hi => ck i hi z.2 ⟨hz.2.1.le,hz.2.2⟩)
  change Integrable (fun z : ℝ×ℝ => B z.1 z.2) μ at IB
  change Integrable (fun z : ℝ×ℝ => D z.1 z.2) μ at ID
  change Integrable (fun z : ℝ×ℝ => U z.1 z.2) μ at IU
  change Integrable (fun z : ℝ×ℝ => V z.1 z.2) μ at IV
  have P := integral_mono_ae (IB.add (ID.const_mul (ν/2))) ((IU.const_mul α).add (IV.const_mul β)) A
  change (∫ z,B z.1 z.2+(ν/2)*D z.1 z.2 ∂μ)≤∫ z,α*U z.1 z.2+β*V z.1 z.2 ∂μ at P
  rw [integral_add IB (ID.const_mul (ν/2)),integral_add (IU.const_mul α) (IV.const_mul β),integral_const_mul,
    integral_const_mul,integral_const_mul,PB,PD,PU,PV] at P
  have exactB := local_dissipation_balance J ν η a b ab cj dx dt
  change (∫ y in (-1:ℝ)..1,K 0 y*(u b y)^2/2-K 0 y*(u a y)^2/2)=∫ t in a..b,∫ y in (-1:ℝ)..1,B t y at exactB
  have Cu (t : ℝ) (ht : t∈Icc a b) : ContinuousOn (u t) (Icc (-1:ℝ) 1) :=
    C0.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht,hz⟩)
  have Ca := (Cu a ⟨le_rfl,ab⟩).pow 2
  have Cb := (Cu b ⟨ab,le_rfl⟩).pow 2
  have cK := (finite_HL_energy_cutoff_cont 0).continuousOn (s:=Icc (-1:ℝ) 1)
  have low := intervalIntegral.integral_mono_on (μ:=volume) lh ((Ca.intervalIntegrable_of_Icc lh).const_mul (-C/2))
    ((((cK.mul Cb).div_const 2).sub ((cK.mul Ca).div_const 2)).intervalIntegrable_of_Icc lh)
    (fun y hy => by
      have price := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ck 0 (by decide) y hy)) (sq_nonneg (u a y))
      have pos := mul_nonneg (finite_HL_energy_cutoff_nonneg y) (sq_nonneg (u b y))
      change (-C/2)*(u a y)^2≤K 0 y*(u b y)^2/2-K 0 y*(u a y)^2/2
      linarith only [price,pos])
  rw [intervalIntegral.integral_const_mul] at low
  change (-C/2)*(∫ y in (-1:ℝ)..1,(u a y)^2)≤∫ y in (-1:ℝ)..1,K 0 y*(u b y)^2/2-K 0 y*(u a y)^2/2 at low
  rw [exactB] at low
  change (ν/2)*(∫ t in a..b,∫ y in (-1:ℝ)..1,D t y)≤
    (C/2)*(∫ y in (-1:ℝ)..1,(u a y)^2)+α*(∫ t in a..b,∫ y in (-1:ℝ)..1,U t y)+β*(∫ t in a..b,∫ y in (-1:ℝ)..1,V t y)
  linarith only [low,P]
end KS.Stability