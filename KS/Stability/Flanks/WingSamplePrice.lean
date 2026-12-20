import KS.Stability.DeepWings.ActualGalileanVarianceBridge
import KS.Stability.DeepWings.ActualAsymmetricWingCutoff
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On either physical wing change from the envelope platform to the
signed real flank sample, then return to the identical Galilean window. -/
theorem macro_flank_wing_sample_price (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t rad h V r s B : ℝ} (tp : 0<t) (rp : 0<rad) (hp : 0<h) (vp : 0<V)
    (wide : 40*h*V≤rad) (rn : r≠0)
    (side : (r=rad ∧ s= -1) ∨ (r= -rad ∧ s=1))
    (bp : 0≤B) (cap : ∀ y,|(unitFlankKernel y).re|≤B)
    (p epoch z m c d : ℝ) (cd : c≤d)
    (guard : Icc (z-3*rad) (z+3*rad) ⊆ Icc c d) :
    let o:=p*(t-epoch)
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let ζ:=fun x=>η (s*(x-z))
    let S:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rn) (z+o)) t
    let U:=physicalKSHeightSlope φ hφ t
    let Q:=∫ x in c..d,ζ x*(physicalKSGalileanVelocity φ hφ p epoch t x-m)^2
    (∫ y,ζ (y-o)*(U y-S)^2)≤(2+12*B)*Q := by
  intro o η ζ S U Q
  obtain ⟨smooth,range,flat,off,_⟩:=deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5)
    (by positivity) (by positivity) (by linarith only [wide,mul_pos hp vp])
  let a:=z+o-3*rad
  let b:=z+o+3*rad
  have ab : a≤b:=by dsimp [a,b];linarith
  let χ:=fun y=>ζ (y-o)
  have hc : Continuous χ:=smooth.continuous.comp (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const))
  have g : ∀ y,χ y≠0 → y∈Ioo a b:=by
    intro y hy
    have mem : s*(y-o-z)∈Icc (8*h*V) (4*(3*rad/5)):=by
      by_contra out
      exact hy (off _ out)
    dsimp [a,b]
    rcases side with ⟨_,hs⟩|⟨_,hs⟩ <;> rw [hs] at mem <;> rcases mem with ⟨l,u⟩ <;> constructor <;> linarith only [l,u,rp,mul_pos hp vp]
  have sp (y : ℝ) (hy : r⁻¹*(z+o-y)∈Icc (1:ℝ) 2) : y∈Ioo a b ∧ 1≤χ y:=by
    have e : s*(y-o-z)=rad*(r⁻¹*(z+o-y)):=by
      rcases side with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> field_simp <;> ring
    have eq1 : χ y=1:=by
      apply flat
      rw [e]
      have l:=mul_le_mul_of_nonneg_left hy.1 rp.le
      have u:=mul_le_mul_of_nonneg_left hy.2 rp.le
      constructor <;> linarith only [l,u,wide,rp,mul_pos hp vp]
    exact ⟨g y (by rw [eq1];norm_num),eq1.ge⟩
  have width : (∫ y in a..b,χ y)≤6*rad:=by
    calc
      _ ≤ ∫ y in a..b,(1:ℝ):=intervalIntegral.integral_mono_on ab (hc.intervalIntegrable a b) (intervalIntegrable_const) (fun y _=>(range _).2)
      _ = _:=by simp [a,b];ring
  have pay:=(actual_deep_wing_sampled_variance_transfer φ hφ (m:=m+p) tp rn ab bp χ hc (fun y _=>(range _).1) sp cap width).2
  have eqbox (v : ℝ) {a' b' : ℝ} (le' : a'≤b') (room : Ioo a b ⊆ Ioc a' b') :
      (∫ y in a'..b',χ y*(U y-v)^2)=∫ y,χ y*(U y-v)^2:=by
    rw [intervalIntegral.integral_of_le le']
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [show χ y=0 from by by_contra hn;exact hy (room (g y hn)),zero_mul]
  have inc : Ioo a b⊆Ioc (c+o) (d+o):=by
    have l:=(guard (left_mem_Icc.mpr (by linarith : z-3*rad≤z+3*rad))).1
    have u:=(guard (right_mem_Icc.mpr (by linarith : z-3*rad≤z+3*rad))).2
    intro y hy
    rcases hy with ⟨yl,yu⟩
    dsimp [a,b] at yl yu
    constructor <;> linarith
  have shift:=actual_deep_wing_physical_variance_eq_galilean φ hφ p epoch t c d m ζ
  change (∫ y in (c+o)..(d+o),χ y*(U y-(m+p))^2)=Q at shift
  have eqQ := (eqbox (m+p) ab Ioo_subset_Ioc_self).trans ((eqbox (m+p) (show c+o≤d+o by linarith) inc).symm.trans shift)
  change (∫ y in a..b,χ y*(U y-S)^2)≤(2+2*(6*rad)*(B*|r|⁻¹))*(∫ y in a..b,χ y*(U y-(m+p))^2) at pay
  have ar : |r|=rad:=by rcases side with ⟨e,_⟩|⟨e,_⟩ <;> simp [e,abs_of_pos rp]
  rw [eqbox S ab Ioo_subset_Ioc_self,eqQ,ar,show 2+2*(6*rad)*(B*rad⁻¹)=2+12*B by field_simp;ring] at pay
  exact pay
end KS.Stability
