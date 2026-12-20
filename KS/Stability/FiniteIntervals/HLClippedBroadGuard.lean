import KS.Stability.FiniteIntervals.HLClippedReserve
open Set
namespace KS.Stability
/-- Fixed fractions of the entire original physical shallow neighbourhood
remain for subsequent center and terminal-time translations at every level. -/
theorem finite_HL_clipped_broad_guard {V κ j r h Q a b u v x₀ rs : ℝ} (hV : 1≤V)
    (hk : 0<κ) (hk₁ : κ≤1) (hj : 0≤j) (hr : 0<r) (hh : 0<h) (sp : 0<rs)
    (old : r^2=V^(-(2/3:ℝ))) (age : h/r^4=V^j) (outer : Q/r=V^(j-κ/4)) :
    let M := (r^3)⁻¹
    let L := V^(κ/20)
    let σ := V^(-κ)
    let δ := V^(-κ/8)
    let T := r^4*L
    let W := r*L
    let Dtime := h*σ/(8*rs^4)
    let S := h*M*σ/(8*rs)
    let s₀ := b-2*T
    let reach := rs*S+M*(rs^4*Dtime)+2*M*T
    let wall := 3*Q/δ+2*Q
    a≤b-h → x₀∈Ioo (u+4*h*M) (v-4*h*M) → δ≤1/4 → 100*L≤V^(j-κ) →
    a≤s₀-rs^4*Dtime-r^3*Q/δ ∧ b-(s₀-rs^4*Dtime)≤h*σ ∧ reach+10*W≤h*M*σ ∧
      u+wall<x₀-reach-10*W ∧ x₀+reach+10*W<v-wall ∧
      u≤x₀-reach-11*W ∧ x₀+reach+11*W≤v := by
  intro M L σ δ T W Dtime S s₀ reach wall history inside quarter width
  have vp := zero_lt_one.trans_le hV
  have lp : 0<L := Real.rpow_pos_of_pos vp _
  have Mp : 0<M := inv_pos.mpr (pow_pos hr _)
  have σp : 0<σ := Real.rpow_pos_of_pos vp _
  have wpos : 0<W := mul_pos hr lp
  have time : rs^4*Dtime=h*σ/8 := by dsimp [Dtime]; field_simp [sp.ne']
  have space : rs*S=h*M*σ/8 := by dsimp [S]; field_simp [sp.ne']
  have δb : σ≤δ := Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have st := mul_le_mul_of_nonneg_left (δb.trans quarter) hh.le
  have sx := mul_le_mul_of_nonneg_left (δb.trans quarter) (mul_nonneg hh.le Mp.le)
  obtain ⟨_,_,ageguard,wallguard,_⟩ := finite_HL_clipped_reserve hV hk hk₁ hj hr hh old age outer (rfl : L=V^(κ/20))
  change r^3*Q/δ=h*δ at ageguard
  change wall≤5*(h*M)*δ at wallguard
  have wall' := wallguard.trans (mul_le_mul_of_nonneg_left quarter (by positivity))
  have dt := mul_le_mul_of_nonneg_left quarter hh.le
  have hs : h*σ=r^4*V^(j-κ) := by
    dsimp only [σ]; rw [Real.rpow_sub vp,Real.rpow_neg vp.le,←age]; field_simp [hr.ne',(Real.rpow_pos_of_pos vp κ).ne']
  have tfee : 100*T≤h*σ := by rw [hs]; dsimp only [T]; nlinarith only [mul_le_mul_of_nonneg_left width (pow_nonneg hr.le 4)]
  have scale : M*T=W := by dsimp [M,T,W]; field_simp [hr.ne']
  have wfee : 100*W≤h*M*σ := by nlinarith only [mul_le_mul_of_nonneg_left tfee Mp.le,congrArg (fun x : ℝ => 100*x) scale]
  have span : reach+11*W≤h*M*σ := by dsimp only [reach]; rw [time,space,show 2*M*T=2*W by rw [mul_assoc,scale]]; nlinarith only [wfee,wpos]
  dsimp only [s₀]; rw [time,ageguard]
  refine ⟨by nlinarith only [history,tfee,dt,st,hh,mul_pos hh σp],by nlinarith only [tfee,mul_pos hh σp],by linarith only [span,wpos],?_,?_,?_,?_⟩
  all_goals nlinarith only [inside.1,inside.2,wall',span,sx,wpos,mul_pos hh Mp]
end KS.Stability
