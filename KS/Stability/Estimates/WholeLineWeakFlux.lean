import KS.Stability.Estimates.HeightConjugationForm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter MeasureTheory Real
open scoped Topology

namespace KS.Stability

/-- No boundary term remains for a locally absolutely continuous flux when
both the flux and its a.e. derivative are integrable over the real line. -/
theorem whole_line_weak_flux (F D : ℝ → ℝ)
    (hF : Integrable F volume) (hD : Integrable D volume)
    (hAC : ∀ a c, AbsolutelyContinuousOnInterval F a c)
    (he : deriv F =ᵐ[volume] D) : (∫ x, D x) = 0 := by
  have hFTC (a c : ℝ) : ∫ x in a..c, D x = F c - F a := by
    rw [← (hAC a c).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (he.symm.mono fun x hx _ => hx)
  let R := F 0 + ∫ x in Ioi (0 : ℝ), D x
  let L := F 0 - ∫ x in Iic (0 : ℝ), D x
  have hR : Tendsto F atTop (𝓝 R) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hD.integrableOn tendsto_id).const_add (F 0)).congr
      fun x => by rw [hFTC]; simp only [id_eq]; ring
  have hL : Tendsto F atBot (𝓝 L) :=
    ((intervalIntegral_tendsto_integral_Iic 0 hD.integrableOn tendsto_id).const_sub (F 0)).congr
      fun x => by rw [hFTC]; simp only [id_eq]; ring
  have Rzero : R = 0 := by
    have H : IntegrableAtFilter F atTop volume := ⟨Ioi 0,Ioi_mem_atTop _,hF.integrableOn⟩
    apply H.eq_zero_of_tendsto _ hR
    intro S hS
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hS
    rw [← top_le_iff, ← volume_Ici (a := b)]
    exact measure_mono hb
  have Lzero : L = 0 := by
    have H : IntegrableAtFilter F atBot volume := ⟨Iic 0,Iic_mem_atBot _,hF.integrableOn⟩
    apply H.eq_zero_of_tendsto _ hL
    intro S hS
    obtain ⟨b,hb⟩ := mem_atBot_sets.mp hS
    rw [← top_le_iff, ← volume_Iic (a := b)]
    exact measure_mono hb
  have hsum : (∫ x, D x) = (∫ x in Iic (0 : ℝ), D x) + ∫ x in Ioi (0 : ℝ), D x := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hD.integrableOn hD.integrableOn,
      Iic_union_Ioi,Measure.restrict_univ]
  dsimp only [R] at Rzero
  dsimp only [L] at Lzero
  linarith


/-- Weak integration by parts for the mixed slope term on the entire real line.
The multiplier slope can be merely Lipschitz, as for the physical gap layers. -/
theorem mixed_slope_integral (A Y : ℝ → ℝ) {K : NNReal} (hA : LipschitzWith K A)
    (hY : Differentiable ℝ Y) (hY₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hZ : MemLp (fun x => A x ^ 2 * Y x) 2 volume)
    (hH : MemLp (fun x => deriv A x * Y x) 2 volume)
    (hT : MemLp (fun x => A x * deriv Y x) 2 volume)
    (hY₁ : MemLp (deriv Y) 2 volume) (hD : MemLp (deriv (deriv Y)) 2 volume) :
    (∫ x, (A x * deriv Y x)^2) ≤ (∫ x, (deriv (deriv Y) x)^2)/64 +
      64 * (∫ x, (A x ^ 2 * Y x)^2) + 4 * (∫ x, (deriv A x * Y x)^2) := by
  let Z := fun x => A x^2 * Y x
  let H := fun x => deriv A x * Y x
  let T := fun x => A x * deriv Y x
  let D := deriv (deriv Y)
  let f := fun x => Z x * deriv Y x
  let df := fun x => (T x)^2 + Z x * D x + 2 * (H x * T x)
  have prod {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
      Integrable (fun x => u x * v x) volume := memLp_one_iff_integrable.mp (hu.fun_mul hv)
  have hs {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hdf : Integrable df volume := ((hs hT).add (prod hZ hD)).add ((prod hH hT).const_mul 2)
  have hflux : (∫ x, df x) = 0 := by
    apply whole_line_weak_flux f df (prod hZ hY₁) hdf
    · intro a c
      have h := hA.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := c)
      simpa only [f,Z,sq] using (((h.fun_mul h).fun_mul (hYac a c)).fun_mul (hY₁ac a c))
    · filter_upwards [hA.ae_differentiableAt_real,hY₂] with x hx hx'
      have he := ((((hx.hasDerivAt.pow 2).mul (hY x).hasDerivAt).mul hx'.hasDerivAt)).deriv
      change deriv (A^2 * Y * deriv Y) x = _
      rw [he]
      simp only [df,T,H,Z,D,Pi.mul_apply,Pi.pow_apply]
      ring
  have hpoint (x : ℝ) : (T x)^2 ≤ 2*df x + (1/64 : ℝ)*(D x)^2 + 64*(Z x)^2 + 4*(H x)^2 := by
    dsimp only [df]
    nlinarith only [sq_nonneg (T x+2*H x),sq_nonneg (D x/8+8*Z x)]
  have h₀ := hdf.const_mul 2
  have h₁ := (hs hD).const_mul (1/64 : ℝ)
  have h₂ := (hs hZ).const_mul 64
  have h₃ := (hs hH).const_mul 4
  have h := integral_mono (hs hT) (((h₀.add h₁).add h₂).add h₃) hpoint
  change (∫ x, (T x)^2) ≤ ∫ x, 2*df x + (1/64 : ℝ)*(D x)^2 + 64*(Z x)^2 + 4*(H x)^2 at h
  have hadd (u v w z : ℝ → ℝ) (hu : Integrable u) (hv : Integrable v)
      (hw : Integrable w) (hz : Integrable z) :
      (∫ x, u x + v x + w x + z x) = (∫ x, u x)+(∫ x, v x)+(∫ x, w x)+∫ x, z x := by
    rw [integral_add (f := fun x => u x+v x+w x) ((hu.add hv).add hw) hz,
      integral_add (f := fun x => u x+v x) (hu.add hv) hw, integral_add hu hv]
  rw [hadd (fun x => 2*df x) (fun x => (1/64 : ℝ)*(D x)^2) (fun x => 64*(Z x)^2)
    (fun x => 4*(H x)^2) h₀ h₁ h₂ h₃] at h
  simp only [integral_const_mul,hflux,mul_zero,zero_add] at h
  change (∫ x, (T x)^2) ≤ (∫ x, (D x)^2)/64 + 64*(∫ x, (Z x)^2) + 4*(∫ x, (H x)^2)
  linarith


/-- Local coercivity modulo the derivatives of the two L¹ fluxes.
Here T=A Y', H=A'Y, Z=A²Y, D=Y'', and W=A Y. -/
theorem spatial_coercivity_fluxes (Y P D T H Z W : ℝ) :
    -(D+Z)^2 + (2*T+H)^2 + P^2 - W^2 ≤
      -(5/16 : ℝ)*D^2 + 513*Z^2 + 34*H^2 + 4*Y^2 +
      16*(T^2+Z*D+2*(H*T)) + (P^2+Y*D) := by
  nlinarith only [sq_nonneg (D+2*Z),sq_nonneg (2*T-H),sq_nonneg (T+2*H),
    sq_nonneg (D/8+8*Z),sq_nonneg (D/4+2*Y),sq_nonneg W]


theorem gradient_interpolation (Y : ℝ → ℝ)
    (hY : Differentiable ℝ Y) (hY₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (h₀ : MemLp Y 2 volume) (h₁ : MemLp (deriv Y) 2 volume) (h₂ : MemLp (deriv (deriv Y)) 2 volume) :
    (∫ x, (deriv Y x)^2) ≤ (∫ x, (deriv (deriv Y) x)^2)/16 + 4*(∫ x, (Y x)^2) := by
  let D := deriv (deriv Y)
  let P := deriv Y
  let F := fun x => Y x * P x
  let d := fun x => (P x)^2 + Y x * D x
  have hs {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hd : Integrable d volume := (hs h₁).add (memLp_one_iff_integrable.mp (h₀.fun_mul h₂))
  have hflux : (∫ x, d x) = 0 := by
    apply whole_line_weak_flux F d (memLp_one_iff_integrable.mp (h₀.fun_mul h₁)) hd
    · exact fun a c => (hYac a c).fun_mul (hY₁ac a c)
    · filter_upwards [hY₂] with x hx
      change deriv (Y * deriv Y) x = _
      rw [(((hY x).hasDerivAt).mul hx.hasDerivAt).deriv]
      dsimp only [d,P,D,Pi.mul_apply]
      ring
  have hp (x : ℝ) : (P x)^2 ≤ d x + (1/16 : ℝ)*(D x)^2 + 4*(Y x)^2 := by
    dsimp only [d]
    nlinarith only [sq_nonneg (D x/4 + 2*Y x)]
  have hD := (hs h₂).const_mul (1/16 : ℝ)
  have hY₀ := (hs h₀).const_mul 4
  have H := integral_mono (hs h₁) ((hd.add hD).add hY₀) hp
  change (∫ x, (P x)^2) ≤ ∫ x, d x + (1/16 : ℝ)*(D x)^2 + 4*(Y x)^2 at H
  rw [integral_add (f := fun x => d x + (1/16 : ℝ)*(D x)^2) (hd.add hD) hY₀,
    integral_add (f := d) hd hD, integral_const_mul, integral_const_mul, hflux] at H
  change (∫ x, (P x)^2) ≤ (∫ x, (D x)^2)/16 + 4*(∫ x, (Y x)^2)
  linarith


/-- Whole-line coercivity of the signed spatial form used by the height equation. -/
theorem spatial_coercivity (A Y : ℝ → ℝ) {K : NNReal} (hA : LipschitzWith K A)
    (hY : Differentiable ℝ Y) (hY₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hY₀ : MemLp Y 2 volume) (hY₁ : MemLp (deriv Y) 2 volume)
    (hD : MemLp (deriv (deriv Y)) 2 volume)
    (hZ : MemLp (fun x => A x ^ 2 * Y x) 2 volume)
    (hH : MemLp (fun x => deriv A x * Y x) 2 volume)
    (hT : MemLp (fun x => A x * deriv Y x) 2 volume)
    (hW : MemLp (fun x => A x * Y x) 2 volume) :
    let D := deriv (deriv Y)
    let Z := fun x => A x^2 * Y x
    let H := fun x => deriv A x * Y x
    (∫ x, -(D x+Z x)^2 + (2*(A x * deriv Y x)+H x)^2 + (deriv Y x)^2 - (A x*Y x)^2)
      ≤ -(5/16 : ℝ)*(∫ x, (D x)^2) + 513*(∫ x, (Z x)^2) +
        34*(∫ x, (H x)^2) + 4*(∫ x, (Y x)^2) := by
  dsimp only
  let D := deriv (deriv Y)
  let Z := fun x => A x^2 * Y x
  let H := fun x => deriv A x * Y x
  let T := fun x => A x * deriv Y x
  let W := fun x => A x * Y x
  let P := deriv Y
  have hs {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hDZ : Integrable (fun x => (D x + Z x)^2) volume := hs (hD.add hZ)
  have hTH : Integrable (fun x => (2*T x + H x)^2) volume := hs ((hT.const_mul 2).add hH)
  have hd := (hs hD).const_mul (-(1/2 : ℝ))
  have ht := (hs hT).const_mul 8
  have hh := (hs hH).const_mul 2
  have h₁ : -(∫ x, (D x+Z x)^2) ≤ -(1/2 : ℝ)*(∫ x, (D x)^2) + ∫ x, (Z x)^2 := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add hd (hs hZ)]
    apply integral_mono hDZ.neg (hd.add (hs hZ))
    intro x
    change -(D x + Z x)^2 ≤ _ * (D x)^2 + (Z x)^2
    nlinarith only [sq_nonneg (D x+2*Z x)]
  have h₂ : (∫ x, (2*T x+H x)^2) ≤ 8*(∫ x, (T x)^2) + 2*(∫ x, (H x)^2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ht hh]
    apply integral_mono hTH (ht.add hh)
    intro x
    change (2*T x + H x)^2 ≤ 8*(T x)^2 + 2*(H x)^2
    nlinarith only [sq_nonneg (2*T x-H x)]
  have h₃ := mixed_slope_integral A Y hA hY hY₂ hYac hY₁ac hZ hH hT hY₁ hD
  have h₄ := gradient_interpolation Y hY hY₂ hYac hY₁ac hY₀ hY₁ hD
  have h₅ : 0 ≤ ∫ x, (W x)^2 := integral_nonneg fun x => sq_nonneg _
  change (∫ x, -(D x+Z x)^2 + (2*T x + H x)^2 + (P x)^2 - (W x)^2) ≤
    -(5/16 : ℝ)*(∫ x, (D x)^2) + 513*(∫ x, (Z x)^2) + 34*(∫ x, (H x)^2) + 4*(∫ x, (Y x)^2)
  rw [integral_sub (f := fun x => -(D x+Z x)^2 + (2*T x+H x)^2 + (P x)^2)
    ((hDZ.neg.add hTH).add (hs hY₁)) (hs hW),
    integral_add (f := fun x => -(D x+Z x)^2 + (2*T x + H x)^2) (hDZ.neg.add hTH) (hs hY₁),
    integral_add (f := fun x => -(D x+Z x)^2) hDZ.neg hTH, integral_neg]
  change (∫ x, (T x)^2) ≤ _ at h₃
  change (∫ x, (P x)^2) ≤ _ at h₄
  linarith only [h₁,h₂,h₃,h₄,h₅]


end KS.Stability
