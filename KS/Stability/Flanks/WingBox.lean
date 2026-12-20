import KS.Stability.Flanks.ShapeCutoff
open Set MeasureTheory Filter SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Truncating either measured lab wing by the phase integration box
can only decrease its positive square; their joint mass is O(rad). -/
theorem macro_flank_wing_box {rad h V : ℝ} (rp : 0<rad) (hp : 0<h)
    (vp : 0<V) (wide : 40*h*V≤rad) (z l r : ℝ) (lr : l≤r) :
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let L:=fun x=>η (z-x)
    let R:=fun x=>η (x-z)
    (∫ x in l..r,L x+R x)≤12*rad ∧
    ∀ f : ℝ→ℝ,Continuous f → (∀ x,0≤f x) →
    (∫ x in l..r,L x*f x)≤∫ x,L x*f x ∧ (∫ x in l..r,R x*f x)≤∫ x,R x*f x := by
  intro η L R
  obtain ⟨smooth,range,_,off,_⟩:=deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity) (by linarith only [wide,mul_pos hp vp])
  let a:=z-3*rad
  let b:=z+3*rad
  have ab : a≤b:=by dsimp only [a,b];linarith
  have out (x : ℝ) (hx : x∉Ioc a b) : L x=0 ∧ R x=0:=by
    constructor <;> apply off <;> intro hy <;> apply hx <;>
      dsimp only [a,b] <;> constructor <;> linarith only [hy.1,hy.2,rp,mul_pos hp vp]
  have contL : Continuous L:=smooth.continuous.comp (continuous_const.sub continuous_id)
  have contR : Continuous R:=smooth.continuous.comp (continuous_id.sub continuous_const)
  have ckL : HasCompactSupport L:=HasCompactSupport.intro (K:=Icc a b) isCompact_Icc
    (fun x hx=>(out x (fun H=>hx (Ioc_subset_Icc_self H))).1)
  have ckR : HasCompactSupport R:=HasCompactSupport.intro (K:=Icc a b) isCompact_Icc
    (fun x hx=>(out x (fun H=>hx (Ioc_subset_Icc_self H))).2)
  have pos (x : ℝ) : 0≤L x+R x:=add_nonneg (range _).1 (range _).1
  constructor
  · have full : (∫ x in a..b,L x+R x)=∫ x,L x+R x:=by
      rw [intervalIntegral.integral_of_le ab]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [(out x hx).1,(out x hx).2,add_zero])
    rw [intervalIntegral.integral_of_le lr]
    apply (setIntegral_le_integral ((contL.integrable_of_hasCompactSupport ckL).add
      (contR.integrable_of_hasCompactSupport ckR)) (Eventually.of_forall pos)).trans
    change (∫ x,L x+R x)≤12*rad
    rw [←full]
    calc
      _ ≤ ∫ x in a..b,(2:ℝ):=intervalIntegral.integral_mono_on ab ((contL.add contR).intervalIntegrable a b) intervalIntegrable_const
        (fun x _=>by change L x+R x≤2;linarith only [(range (z-x)).2,(range (x-z)).2])
      _ = _ := by simp [a,b];ring
  · intro f fc fp
    rw [intervalIntegral.integral_of_le lr,intervalIntegral.integral_of_le lr]
    exact ⟨setIntegral_le_integral ((contL.mul fc).integrable_of_hasCompactSupport ckL.mul_right)
      (Eventually.of_forall (fun x=>mul_nonneg (range _).1 (fp x))),
      setIntegral_le_integral ((contR.mul fc).integrable_of_hasCompactSupport ckR.mul_right)
      (Eventually.of_forall (fun x=>mul_nonneg (range _).1 (fp x)))⟩
end KS.Stability
