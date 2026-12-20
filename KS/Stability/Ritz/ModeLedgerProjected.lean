import KS.Stability.Ritz.ModeLedgerActualForm
import KS.Stability.Ritz.ScriptGalerkin
import KS.Stability.Ritz.StepNorm

open MeasureTheory Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace KS.Stability.RitzModeLedger

noncomputable def gridPoint (i : ℕ) : ℝ := (i:ℝ)/128

noncomputable def projected (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range 4096, f i * shockRitzBasis (gridPoint i) (1/128) x

noncomputable def measured (T Y b : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) : ℝ :=
  (∫ p : ℝ × ℝ, shockRitzKernel T Y p.1 p.2 * P p.1 * P p.2
    ∂ritzHalfMeasure.prod ritzHalfMeasure) -
    (∫ x, b x * P x ∂ritzHalfMeasure)^2/c

theorem projected_norm (f : ℕ → ℝ) : MemLp (projected f) 2 ritzHalfMeasure ∧
    (∫ x,(projected f x)^2 ∂ritzHalfMeasure) = energy f := by
  change MemLp (fun x => projected f x) 2 ritzHalfMeasure ∧ _
  simpa only [projected,gridPoint,energy,N,mul_one_div] using
    shock_ritz_step_norm 4096 f (by norm_num : (0:ℝ)<1/128)

theorem measured_projected (T Y W b : ℝ → ℝ) (tc : Continuous T) (yc : Continuous Y)
    (bc : Continuous b) (c : ℝ) (f : ℕ → ℝ) :
    let F := fun i => RitzFiniteFields.channel (gridPoint i) T Y W
    let row := fun i => (∫ x : ℝ in 0..(1/128:ℝ),b (gridPoint i+x)) * Real.sqrt 128
    measured T Y b c (projected f) =
      triangle (fun i => F i 0) (fun i => F i 1) (fun i => F i 2) f - (line row f)^2/c := by
  intro F row
  let X := fun i => F i 0
  let V := fun i => F i 1
  let Z := fun i => F i 2
  let M := fun i j : ℕ => if i < j then X j+(gridPoint j-(gridPoint i+1/256))*V j
    else if j < i then X i+(gridPoint i-(gridPoint j+1/256))*V i else Z i
  have K := shock_ritz_script_galerkin T Y b tc yc bc 4096 f (by norm_num : (0:ℝ)<1/128) c
  have G := shock_ritz_script_triangle 4096 X V Z gridPoint (fun i => gridPoint i+1/256) f
  change (∑ i ∈ range 4096,∑ j ∈ range 4096,f i*f j*M i j)=triangle X V Z f at G
  have sr : ∀ a : ℝ, a/Real.sqrt (1/128:ℝ) = a*Real.sqrt 128 := by
    intro a; rw [Real.sqrt_div (by norm_num),Real.sqrt_one]; field_simp
  have t2 : (2:ℝ)/(1/128) = 256 := by norm_num
  have t1 : (1:ℝ)/(1/128) = 128 := by norm_num
  have half : (1/128:ℝ)/2 = 1/256 := by norm_num
  have zz (i : ℕ) : Z i = 256*(∫ t:ℝ in 0..(1/128:ℝ),t*T (gridPoint i+t))+
      128*(∫ t:ℝ in 0..(1/128:ℝ),t^2*Y (gridPoint i+t)) := by rfl
  have S : measured T Y b c (projected f) =
      (∑ i ∈ range 4096, ∑ j ∈ range 4096, f i*f j*M i j) - (∑ i ∈ range 4096,f i*row i)^2/c := by
    simpa only [measured,projected,gridPoint,M,X,V,zz,F,RitzFiniteFields.channel,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons,
      Nat.reduceAdd,mul_one_div,t2,t1,half,sr,line,N,row] using K
  have L : (∑ i ∈ range 4096,f i*row i) = line row f :=
    sum_congr rfl (fun i _ => mul_comm _ _)
  exact S.trans (by rw [G,L])

end KS.Stability.RitzModeLedger