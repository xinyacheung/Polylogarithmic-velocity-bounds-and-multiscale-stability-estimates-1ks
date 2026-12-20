import KS.Stability.DeepWings.ActualMacroSampleRate
import KS.Stability.DeepWings.ActualScheduledVarianceClosed

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- This consumer uses the same asymmetric profile, actual short
layer and measured platform as the scheduled variance. Kernels keep
their original signed macro radius, including the outer edge at
twice that radius. -/
theorem PhysicalFiniteHeightLayer.wing_actual_scheduled_parameter_rate {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ)
    {a b rad r sign K L R s B : ℝ} (ap : 0<j.a) (J1 : 1≤(j.L:ℝ))
    (ab : a≤b) (lo : j.a<a) (hi : b≤j.b) (past : s≤a)
    (wide : 40*j.age*(j.L:ℝ)≤rad) (rad1 : 1≤rad)
    (side : (r=rad ∧ sign= -1) ∨ (r= -rad ∧ sign=1))
    (Bp : 0≤B) (kern : ∀ y,|(schwartzDerivative 1 unitFlankKernel y).re|≤B)
    (z m : ℝ→ℝ) (zL : LipschitzOnWith j.L z (Icc a b))
    (bounds : ∀ t∈Icc a b,
      j.u+(5*j.age+(t-s))*j.L<L-j.L*(t-s) ∧ R+j.L*(t-s)<j.v-(5*j.age+(t-s))*j.L ∧
      L≤z t-4*rad-2*j.age*j.L-j.L*(t-s) ∧ z t+4*rad+2*j.age*j.L+j.L*(t-s)≤R)
    (osc : ∀ t∈Icc a b,MacroFlankRealWingOscillation j t (z t) j.L j.age rad)
    (lip : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let V : ℝ := j.L
    let h := j.age
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let C := fun t=>twoFootEnvelopeIn (H t) h j.u j.v
    let dN := fun n : ℕ=>∫ y,|(schwartzDerivative n unitFlankKernel y).re|
    let C₀ := 2*((dN 4+dN 5)+(dN 2+dN 3)+(dN 1+dN 2))
    let S₀ := 2*V^(1-1/24000:ℝ)
    let rp : r≠0 := by rcases side with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> linarith
    let Z := fun t=>z (projIcc a b ab t)
    let A := fun t=>physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r rp) (z t+j.speed*(t-j.epoch))) t
    let Q := fun t=>∫ y in (j.u+9*h*V)..(j.v-9*h*V),
      deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (sign*(y-Z t))*(U t y-m t)^2
    (∀ t∈Icc a b,m t=deriv (C t) (z t+sign*rad) ∧ |m t|≤V) →
    (∀ t∈Icc a b,∀ y∈Icc j.u j.v,|U t y|≤V) →
    ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      |deriv A t|≤C₀*V*S₀/rad+B/(2*rad^2)*Q t := by
  intro V h H U C dN C₀ S₀ rp Z A Q mc Mi
  have hp := j.hAge
  have vp : 0<V := zero_lt_one.trans_le J1
  have hv := mul_pos hp vp
  have w' : 40*h*V≤rad := wide
  have radp : 0<rad := zero_lt_one.trans_le rad1
  have ar : |r|=rad := by
    rcases side with ⟨eq,_⟩|⟨eq,_⟩ <;> simp only [eq,abs_neg,abs_of_pos radp]
  let c := j.u+9*h*V
  let d := j.v-9*h*V
  let ρ := 8*h*V
  let W := 3*rad/5
  let ζ := fun t x=>deepWingAsymmetricCutoff ρ W (sign*(x-Z t))
  have ZZ (t : ℝ) (ht : t∈Icc a b) : Z t=z t := by
    dsimp only [Z]
    rw [projIcc_of_mem ab ht]
  have ww (t : ℝ) (ht : t∈Icc a b) :=
    actual_deep_wing_short_macro_walls (z:=z t) hp vp
      (show 32*h*V≤rad by nlinarith only [wide,hv]) (sub_nonneg.mpr (past.trans ht.1))
      (bounds t ht).1 (bounds t ht).2.1 (bounds t ht).2.2.1 (bounds t ht).2.2.2
  have wall := ww a ⟨le_rfl,ab⟩
  have cd : c≤d := wall.1
  have guard : Icc c d⊆Ioo (j.u+4*h*V) (j.v-4*h*V) := wall.2.2.1
  have wall_mem (t y : ℝ) (ht : t∈Icc a b) (hy : |y-z t|≤(5/2)*rad) : y∈Icc c d := by
    have yl := abs_le.mp hy
    exact Ioo_subset_Icc_self ((ww t ht).2.1 ⟨by linarith only [yl.1,hv],by linarith only [yl.2,hv]⟩)
  obtain ⟨ζc,ζr,flat,_,_⟩:=deepWingAsymmetricCutoff_fields (ρ:=ρ) (W:=W)
    (show 0<ρ by dsimp only [ρ]; positivity) (show 0<W by dsimp only [W]; positivity)
    (show 2*ρ≤W by dsimp only [ρ,W]; nlinarith only [wide,hv])
  let l := fun t=>if sign=1 then z t+rad/2 else z t-(9/4)*rad
  let u := fun t=>if sign=1 then z t+(9/4)*rad else z t-rad/2
  have eq (t y : ℝ) : sign*(y-z t)=rad*(r⁻¹*(z t-y)) := by
    rcases side with ⟨er,es⟩|⟨er,es⟩ <;> rw [er,es] <;> field_simp [radp.ne'] <;> ring
  have lb (t : ℝ) (ht : t∈Icc a b) : c≤l t ∧ l t≤u t ∧ u t≤d := by
    have hl : |l t-z t|≤(5/2)*rad := by dsimp only [l]; split <;> apply abs_le.mpr <;> constructor <;> linarith only [radp]
    have hu : |u t-z t|≤(5/2)*rad := by dsimp only [u]; split <;> apply abs_le.mpr <;> constructor <;> linarith only [radp]
    exact ⟨(wall_mem t _ ht hl).1,by dsimp only [l,u]; split <;> linarith only [radp],(wall_mem t _ ht hu).2⟩
  have supp (t : ℝ) (_ : t∈Icc a b) (y : ℝ) (hy : r⁻¹*(z t-y)∈Icc (1:ℝ) 2) :
      y∈Ioo (l t) (u t) := by
    have low := mul_le_mul_of_nonneg_left hy.1 radp.le
    have high := mul_le_mul_of_nonneg_left hy.2 radp.le
    rw [←eq] at low high
    rcases side with ⟨_,es⟩|⟨_,es⟩
    · simp only [l,u,es,show (-1:ℝ)≠1 by norm_num,ite_false,neg_one_mul] at low high ⊢
      exact ⟨by linarith only [radp,high],by linarith only [radp,low]⟩
    · simp only [l,u,es,ite_true,one_mul] at low high ⊢
      exact ⟨by linarith only [radp,low],by linarith only [radp,high]⟩
  have plateau (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc (l t) (u t)) : 1≤ζ t y := by
    have b : sign*(y-z t)∈Icc (rad/2) ((9/4)*rad) := by
      rcases side with ⟨_,es⟩|⟨_,es⟩
      · simp only [l,u,es,show (-1:ℝ)≠1 by norm_num,ite_false,neg_one_mul] at hy ⊢
        exact ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
      · simp only [l,u,es,ite_true,one_mul] at hy ⊢
        exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have b₁ : 2*ρ≤rad/2 := by
      calc
        _ = (2/5:ℝ)*(40*h*V) := by dsimp only [ρ]; ring
        _ ≤ (2/5:ℝ)*rad := mul_le_mul_of_nonneg_left w' (by norm_num)
        _ ≤ _ := by linarith only [radp]
    dsimp only [ζ]
    rw [ZZ t ht,flat _ ⟨b₁.trans b.1,by dsimp only [W]; linarith only [b.2]⟩]
  have pData (t : ℝ) (hio : t∈Ioo a b) (y : ℝ) (hy : r⁻¹*(z t-y)∈Icc (1:ℝ) 2) :
      |deriv (C t) y-m t|≤S₀ ∧ H t y-C t y≤4*h*V*S₀ := by
    have ht := Ioo_subset_Icc_self hio
    have t' : t∈Ioo j.a j.b := ⟨lo.trans hio.1,hio.2.trans_le hi⟩
    have low := mul_le_mul_of_nonneg_left hy.1 radp.le
    have high := mul_le_mul_of_nonneg_left hy.2 radp.le
    rw [←eq] at low high
    let lr : ℝ×ℝ := if sign=1 then (z t+2*h*V,z t+(5/2)*rad) else (z t-(5/2)*rad,z t-2*h*V)
    have lr_mem : lr∈({(z t+2*h*V,z t+(5/2)*rad),(z t-(5/2)*rad,z t-2*h*V)} : Set (ℝ×ℝ)) := by
      dsimp only [lr]; split <;> simp
    have Wroom : Icc lr.1 lr.2⊆Icc c d := by
      intro x hx
      apply wall_mem t x ht
      dsimp only [lr] at hx
      split at hx <;> exact abs_le.mpr ⟨by linarith only [hx.1,hv,radp],by linarith only [hx.2,hv,radp]⟩
    have anchor : z t+sign*rad∈Icc lr.1 lr.2 := by
      rcases side with ⟨_,es⟩|⟨_,es⟩ <;>
        simp only [lr,es,show (-1:ℝ)≠1 by norm_num,ite_false,ite_true,neg_one_mul,one_mul] <;>
        constructor <;> nlinarith only [wide,hv,radp]
    have buffer : ∀ x,|x-y|≤4*h*V → x∈Icc lr.1 lr.2 := by
      intro x hx
      obtain ⟨bl,bu⟩ := abs_le.mp hx
      rcases side with ⟨_,es⟩|⟨_,es⟩ <;>
        simp only [lr,es,show (-1:ℝ)≠1 by norm_num,ite_false,ite_true,neg_one_mul,one_mul] at low high ⊢ <;>
        constructor <;> nlinarith only [wide,hv,radp,low,high,bl,bu]
    have pure (x : ℝ) (hx : x∈Icc lr.1 lr.2) :=
      (Mi t ht x ⟨by have xx:=(Wroom hx).1; dsimp only [c] at xx; linarith only [xx,hv],
                  by have xx:=(Wroom hx).2; dsimp only [d] at xx; linarith only [xx,hv]⟩)
    have small (x : ℝ) (hx : x∈Icc lr.1 lr.2) : |deriv (C t) x-m t|≤S₀ := by
      rw [(mc t ht).1]
      exact actual_deep_wing_scheduled_short_slope j (ap.trans (lo.trans_le ht.1)) hp vp
        (Mi t ht) (osc t ht) lr lr_mem (fun _ hx=>guard (Wroom hx)) x hx _ anchor
    have pay := j.wing_platform_fields_from_oscillation ap t' (zero_lt_one.trans_le J1)
      vp.le (Wroom.trans guard) buffer anchor (lip t t') small pure
    refine ⟨small y (buffer y (by simp only [sub_self,abs_zero]; positivity)),?_⟩
    have hy' := (guard (Wroom (buffer y (by simp only [sub_self,abs_zero]; positivity))))
    have he := finiteClippedEnvelopeGap_eq_buffer j.hab j.huv hp j.L.coe_nonneg
      (Ioo_subset_Icc_self t') (Ioo_subset_Icc_self hy') (j.spaceLip t (Ioo_subset_Icc_self t'))
    rw [he] at pay
    exact pay.2.2.2.2.trans_eq (by ring)
  have ζc' (t : ℝ) (_ : t∈Icc a b) : ContinuousOn (ζ t) (Icc c d) :=
    (ζc.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have P₁ := j.wing_actual_rate_at_macro_scale (r:=r) ap ab cd lo.le hi J1
    (ar.symm ▸ rad1) (show 4*h*V≤|r| by rw [ar]; nlinarith only [wide,hv])
    (show 0≤S₀ by dsimp only [S₀]; positivity) Bp guard lip m z l u zL
    (fun t ht=>(mc t ht).2) ζ kern lb supp ζc' (fun t _ y _=>(ζr (sign*(y-Z t))).1) plateau pData
  filter_upwards [P₁] with t pt ht
  have zq : (∫ y in c..d,ζ t y*(U t y-m t)^2)=Q t := rfl
  have G := pt ht
  change |deriv A t|≤C₀*V*S₀/|r|+(B*(|r|⁻¹)^2/2)*(∫ y in c..d,ζ t y*(U t y-m t)^2) at G
  rw [zq,ar] at G
  convert G using 1
  field_simp [radp.ne']


end KS.Stability
