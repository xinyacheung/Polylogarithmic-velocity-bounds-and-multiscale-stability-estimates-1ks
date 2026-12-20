import KS.Stability.Reverse.JointLocalGridClusterAt
import KS.Stability.Reverse.JointLocalStrongCapture
open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- A large actual two-foot jump at the beginning of a genuine short
strong history captures an entire fixed-base interval by its end.
No new grid is chosen on the short tail. -/
theorem reverse_joint_local_grid_maturity (H : ℝ→ℝ→ℝ) (Y : ℤ→ℝ→ℝ) (Z : ℝ→ℝ)
    {a b h S T t k o s L R l f M A W : ℝ} (ab : a≤b) (hp : 0<h)
    (tp : 0<t) (tT : t≤T) (TS : T≤S) (kp : 0<k) (mp : 0≤M) (Ap : 0<A)
    (belt : Icc (L-M*S) (R+M*S)⊆Icc a b)
    (hc : ∀ τ∈Icc 0 S,ContinuousOn (H τ) (Icc a b))
    (lip : ∀ v∈Icc a b,∀ w∈Icc a b, |H 0 v-H 0 w|≤M*|v-w|)
    (close : ∀ τ∈Icc 0 S,0<τ → ∀ y∈Icc (L-M*S) (R+M*S),
      |finiteProtectedHLValue (H τ) a b h y-finiteProtectedHLValue (H 0) a b (h+τ) y|≤h*k^2*τ)
    (marks : ∀ i : ℤ,o+i*s∈Icc L R → Y i 0=o+i*s ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ τ∈Icc 0 S,∀ u∈Icc 0 S,|Y i τ-Y i u|≤M*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h S (Y i))
    (Kz : ℝ≥0) (zl : LipschitzOnWith Kz Z (Icc t T))
    (track : ∀ᵐ τ ∂(volume.restrict (Ioc t T)),
      ∃ l∈Icc a b,∃ r∈Icc a b,
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) q) ∧
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) q) ∧
      A≤((Z τ-l)/h-(Z τ-r)/h)/2 ∧ |deriv Z τ-((Z τ-l)/h+(Z τ-r)/h)/2|≤A/4)
    (hl : l∈Icc a b) (hf : f∈Icc a b)
    (lm : ∀ q∈Icc a b,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) q)
    (fm : ∀ q∈Icc a b,shallowForesightAction (H t) h (Z t) f≤shallowForesightAction (H t) h (Z t) q)
    (jump : 2*A≤(Z t-l)/h-(Z t-f)/h) :
    let ρ := k*Real.sqrt t
    let δ := h*ρ
    let B := (h+8*t)*ρ
    L≤Z t-δ-M*t → Z t+δ+M*t≤R → 6*ρ≤A →
    δ+B<W → W≤h*A/4 → δ+B≤(A/2)*(T-t) →
    ∃ α∈Icc L R,∃ β∈Icc L R,t*A≤β-α ∧ ∀ i : ℤ,o+i*s∈Ioo α β → Y i T=Z T := by
  intro ρ δ B low high noise near short clock
  obtain ⟨α,ia,β,ib,width,arrival⟩ := reverse_joint_local_grid_cluster_at H Y ab hp tp
    (tT.trans TS) kp mp belt hc lip close marks hl hf lm fm low high
  refine ⟨α,ia,β,ib,?_,?_⟩
  · apply le_trans _ width
    exact mul_le_mul_of_nonneg_left (by linarith only [jump,noise]) tp.le
  let Ky : ℝ≥0 := ⟨M,mp⟩
  have sub : Icc t T⊆Icc 0 S := Icc_subset_Icc tp.le TS
  apply reverse_joint_local_strong_capture H Y Z tT hp Ap short Ky Kz zl
    (fun τ hτ => hc τ (sub (Ioc_subset_Icc_self hτ))) track
    (fun i hi => ⟨(arrival i hi).trans_lt near,(arrival i hi).trans clock⟩)
  intro i hi
  have base : o+i*s∈Icc L R := ⟨ia.1.trans hi.1.le,hi.2.le.trans ib.2⟩
  obtain ⟨_,_,cap,vel⟩ := marks i base
  refine ⟨LipschitzOnWith.of_dist_le_mul (fun u hu v hv => cap u (sub hu) v (sub hv)),?_⟩
  filter_upwards [ae_restrict_of_ae vel,ae_restrict_mem measurableSet_Ioc] with τ hit hτ
  exact hit (sub (Ioc_subset_Icc_self hτ))

end KS.Stability
