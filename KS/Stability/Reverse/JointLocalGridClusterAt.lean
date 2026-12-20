import KS.Stability.Reverse.JointLocalGridCluster
import KS.Stability.Reverse.JointLocalIsolatedGrid
open Set Filter MeasureTheory
namespace KS.Stability

/-- Incoming cluster at an arbitrary earlier time on the same already
chosen parent grid; all indices between the two bases are retained. -/
theorem reverse_joint_local_grid_cluster_at (H : ℝ→ℝ→ℝ) (Z : ℤ→ℝ→ℝ)
    {a b h T t k o s L R x l f M : ℝ} (ab : a≤b) (hp : 0<h)
    (tp : 0<t) (tT : t≤T) (kp : 0<k) (mp : 0≤M)
    (belt : Icc (L-M*T) (R+M*T)⊆Icc a b)
    (hc : ∀ τ∈Icc 0 T,ContinuousOn (H τ) (Icc a b))
    (lip : ∀ v∈Icc a b,∀ w∈Icc a b, |H 0 v-H 0 w|≤M*|v-w|)
    (close : ∀ τ∈Icc 0 T,0<τ → ∀ y∈Icc (L-M*T) (R+M*T),
      |finiteProtectedHLValue (H τ) a b h y-finiteProtectedHLValue (H 0) a b (h+τ) y|≤h*k^2*τ)
    (marks : ∀ i : ℤ,o+i*s∈Icc L R → Z i 0=o+i*s ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
      (∀ τ∈Icc 0 T,∀ u∈Icc 0 T,|Z i τ-Z i u|≤M*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i))
    (hl : l∈Icc a b) (hf : f∈Icc a b)
    (lm : ∀ q∈Icc a b,shallowForesightAction (H t) h x l≤shallowForesightAction (H t) h x q)
    (fm : ∀ q∈Icc a b,shallowForesightAction (H t) h x f≤shallowForesightAction (H t) h x q) :
    let ρ := k*Real.sqrt t
    let δ := h*ρ
    let B := (h+8*t)*ρ
    L≤x-δ-M*t → x+δ+M*t≤R →
    ∃ α∈Icc L R,∃ β∈Icc L R,t*((x-l)/h-(x-f)/h-6*ρ)≤β-α ∧
      ∀ i : ℤ,o+i*s∈Ioo α β → |Z i t-x|≤δ+B := by
  intro ρ δ B left right
  have ts : Icc 0 t⊆Icc 0 T := Icc_subset_Icc le_rfl tT
  have mt := mul_le_mul_of_nonneg_left tT mp
  have sub : Icc (L-M*t) (R+M*t)⊆Icc (L-M*T) (R+M*T) := by apply Icc_subset_Icc <;> linarith only [mt]
  have zero : (0:ℝ)∈Icc 0 T := ⟨le_rfl,tp.le.trans tT⟩
  have rpos : 0<ρ := mul_pos kp (Real.sqrt_pos.mpr tp)
  have dp : 0<δ := mul_pos hp rpos
  have ray := reverse_joint_local_protected_grid_rays H (H 0) Z ab hp tp.le kp M mp
    (fun u hu => hc u (ts hu)) (hc 0 zero) lip (sub.trans belt) ⟨left,right⟩
    (fun u hu pos y hy => close u (ts hu) pos y (sub hy)) (by
      intro i hi
      obtain ⟨base,ac,distance,v⟩ := marks i hi
      refine ⟨base,?_,fun u hu => ?_,?_⟩
      · apply ac.mono; rwa [uIcc_of_le tp.le,uIcc_of_le (tp.le.trans tT)]
      · simpa only [abs_of_nonneg hu.1,sub_zero] using distance u (ts hu) 0 zero
      · filter_upwards [v] with u vu hu; exact vu (ts hu))
  have receiver : Icc (x-δ) (x+δ)⊆Icc (L-M*T) (R+M*T) := by
    apply Icc_subset_Icc <;> linarith only [left,right,mt,mul_nonneg mp tp.le]
  obtain ⟨α,ia,β,ib,wide,all⟩ := reverse_joint_local_grid_cluster (H t) (H 0) (fun i => Z i t)
    ab hp tp dp (hc t ⟨tp.le,tT⟩) (hc 0 zero) hl hf lm fm (fun y hy => close t ⟨tp.le,tT⟩ tp y (receiver hy)) ray
  refine ⟨α,ia,β,ib,?_,all⟩
  have scale : (h*k^2*t)/δ=ρ := by
    apply (div_eq_iff dp.ne').2; dsimp only [δ,ρ]
    nlinarith only [congrArg (fun z : ℝ => h*k^2*z) (Real.sq_sqrt tp.le)]
  have ds : δ/(2*h)=ρ/2 := by dsimp only [δ]; field_simp
  have dl : δ/(2*(h+t))≤δ/(2*h) := div_le_div_of_nonneg_left dp.le (by positivity) (by linarith)
  have err : 2*(h*k^2*t)/δ+δ/(2*h)+δ/(2*(h+t))≤3*ρ := by
    linarith only [ds,dl,scale,show 2*(h*k^2*t)/δ=2*((h*k^2*t)/δ) by ring]
  nlinarith only [wide,mul_le_mul_of_nonneg_left err tp.le,dp]

end KS.Stability
