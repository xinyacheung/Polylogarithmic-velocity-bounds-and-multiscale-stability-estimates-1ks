import KS.Stability.DeepWings.ActualGatedAmplitudeFloor

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The positive reference amplitude gives a qualitative Lipschitz
constant for the wave scale on the closed receiver window.
This constant is used for the time trace qualification only. -/
theorem actual_deep_wing_gate_scale_lipschitz {a b a₀ V : ℝ} (ap : 0<a₀) (av : a₀≤V)
    (A : ℝ→ℝ) (K : ℝ≥0) (Al : LipschitzOnWith K A (Icc a b))
    (cap : ∀ t∈Icc a b,A t≤V) :
    let k := fun t=>(max (a₀/4) (A t))^(1/3:ℝ)
    ∃ Kk : ℝ≥0,LipschitzOnWith Kk k (Icc a b) := by
  intro k
  let f := fun t=>max (a₀/4) (A t)
  let d := (a₀/4)^(1/3:ℝ)
  have ep : 0<a₀/4 := by positivity
  have dp : 0<d := Real.rpow_pos_of_pos ep _
  have kp (t : ℝ) : d≤k t := Real.rpow_le_rpow ep.le (le_max_left ..) (by norm_num)
  obtain ⟨fL,kpos,_,_⟩:=actual_deep_wing_gate_amplitude_floor ap av A K Al cap
  let Kk : ℝ≥0 := ⟨(K:ℝ)/(d^2),by positivity⟩
  refine ⟨Kk,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  have ek (x : ℝ) : (k x)^3=f x := (kpos x).2.2
  have tk := kp t
  have sk := kp s
  have kt : 0<k t := dp.trans_le tk
  have ks : 0<k s := dp.trans_le sk
  have xd : d^2≤(k t)^2+k t*k s+(k s)^2 := by
    have e := pow_le_pow_left₀ dp.le tk 2
    linarith only [e,mul_nonneg kt.le ks.le,sq_nonneg (k s)]
  have nd : 0≤(k t)^2+k t*k s+(k s)^2 := (sq_nonneg d).trans xd
  have factor : |f t-f s|=|k t-k s| *((k t)^2+k t*k s+(k s)^2) := by
    rw [←ek t,←ek s,show (k t)^3-(k s)^3=(k t-k s)*((k t)^2+k t*k s+(k s)^2) by ring,
      abs_mul,abs_of_nonneg nd]
  have F := fL.dist_le_mul t ht s hs
  change dist (f t) (f s)≤_ at F
  simp only [Real.dist_eq] at F ⊢
  have Pay := (mul_le_mul_of_nonneg_left xd (abs_nonneg (k t-k s))).trans_eq factor.symm
  have Q := (le_div_iff₀ (show 0<d^2 by positivity)).2 (Pay.trans F)
  exact Q.trans_eq (by change ((K:ℝ)*|t-s|)/d^2=(K:ℝ)/d^2*|t-s|; ring)


end KS.Stability
