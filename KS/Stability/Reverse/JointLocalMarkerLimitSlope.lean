import KS.Stability.Reverse.JointLocalMarkerSpeedRoom
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter
open scoped Topology
namespace KS.Stability

/-- At each differentiability point of a local Euler limit, its derivative
lies between any open bounds on the actual finite-foot velocities there.
This argument passes finite chords to the limit before differentiating. -/
theorem reverse_joint_local_marker_limit_slope
    (H : ℝ → ℝ → ℝ) (Z : ℝ→ℝ) (Y : ℕ→ℝ→ℝ) (v f : ℕ→ℕ→ℝ)
    (N : ℕ→ℕ) (τ : ℕ→ℝ) {a b h T t M m B : ℝ} (mp : 0≤M) (inside : t∈Ioo 0 T)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (cp : ∀ n,0<τ n) (mesh : Tendsto τ atTop (𝓝 0)) (_endtime : ∀ n,(N n:ℝ)*τ n=T)
    (conv : ∀ s∈Icc 0 T,Tendsto (fun n => Y n s) atTop (𝓝 (Z s)))
    (lip : ∀ n,∀ s∈Icc 0 T,∀ q∈Icc 0 T, |Y n s-Y n q|≤M*|s-q|)
    (feet : ∀ n,∀ i<N n, f n i∈Icc a b ∧
      (∀ z∈Icc a b,shallowForesightAction (H (i*τ n)) h (Y n (i*τ n)) (f n i)≤
        shallowForesightAction (H (i*τ n)) h (Y n (i*τ n)) z) ∧ v n i=(Y n (i*τ n)-f n i)/h)
    (chords : ∀ n,∀ l u m B : ℝ, 0≤l → l≤u → u≤T →
      (∀ i<N n, i*τ n<u → l<(i+1:ℕ)*τ n → v n i∈Icc m B) →
      m*(u-l)≤Y n u-Y n l ∧ Y n u-Y n l≤B*(u-l))
    (diff : DifferentiableAt ℝ Z t)
    (vel : ∀ q∈Icc a b,(∀ z∈Icc a b,shallowForesightAction (H t) h (Z t) q≤shallowForesightAction (H t) h (Z t) z) →
      (Z t-q)/h∈Ioo m B) :
    deriv Z t∈Icc m B := by
  have ht : t∈Icc 0 T := ⟨inside.1.le,inside.2.le⟩
  obtain ⟨ε,ep,room⟩ := reverse_joint_local_marker_speed_room H ht hc vel
  let d := min (ε/(4*(1+M))) (T-t)
  have dp : 0<d := lt_min (div_pos ep (by positivity)) (sub_pos.mpr inside.2)
  have ds : d*(4*(1+M))≤ε := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have dt : d≤T-t := min_le_right .. 
  have se : d<ε := by nlinarith only [ds,dp,mul_nonneg dp.le mp]
  have result (u : ℝ) (tu : t<u) (ud : u<t+d) : slope Z t u∈Icc m B := by
    have hu : u∈Icc 0 T := ⟨ht.1.trans tu.le,by linarith only [dt,ud]⟩
    have eventually : ∀ᶠ n : ℕ in atTop,m*(u-t)≤Y n u-Y n t ∧ Y n u-Y n t≤B*(u-t) := by
      have near := (Metric.tendsto_nhds.mp (conv t ht)) d dp
      filter_upwards [mesh (Iio_mem_nhds dp),near] with n hn nz
      apply chords n t u m B ht.1 tu.le hu.2
      intro i hi left right
      have it : (i:ℝ)*τ n∈Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) (cp n).le,left.le.trans hu.2⟩
      have within : |i*τ n-t|<d := by
        change τ n<d at hn
        rw [Nat.cast_add_one,add_mul,one_mul] at right
        exact abs_lt.mpr ⟨by linarith only [right,hn],by linarith only [left,ud]⟩
      have xc := lip n _ it t ht
      have tr := abs_add_le (Y n (i*τ n)-Y n t) (Y n t-Z t)
      rw [sub_add_sub_cancel] at tr
      have xeps : |Y n (i*τ n)-Z t|<ε := by
        change |Y n t-Z t|<d at nz
        nlinarith only [tr,xc,nz,mul_le_mul_of_nonneg_left within.le mp,ds,dp,mul_nonneg dp.le mp]
      obtain ⟨bc,best,vs⟩ := feet n i hi
      have r := room _ it _ (within.trans se) xeps _ bc best
      rw [vs]; exact ⟨r.1.le,r.2.le⟩
    have con := (conv u hu).sub (conv t ht)
    have l := le_of_tendsto_of_tendsto tendsto_const_nhds con (eventually.mono (fun _ q => q.1))
    have r := le_of_tendsto_of_tendsto con tendsto_const_nhds (eventually.mono (fun _ q => q.2))
    rw [slope_def_field]
    exact ⟨(le_div_iff₀ (sub_pos.mpr tu)).2 l,(div_le_iff₀ (sub_pos.mpr tu)).2 r⟩
  have near : ∀ᶠ u in 𝓝[>] t,slope Z t u∈Icc m B := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<t+d by linarith))] with u hu lt
    exact result u hu lt
  exact isClosed_Icc.mem_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp diff.hasDerivAt).2) near

end KS.Stability
