import KS.Stability.Reverse.JointLocalGridMaturity
import KS.Stability.Reverse.JointLocalPhysicalStrongTrack
import KS.Stability.Reverse.JointLocalTrackTimeShift
import KS.Stability.Reverse.JointLocalPhysicalIsolatedGrid
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
set_option maxHeartbeats 300000


namespace KS.Stability

/-- A terminal physical depth produces a mature common-base fiber.
The same previously chosen grid is used for the whole protected window. -/
theorem reverse_joint_local_physical_maturity {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ C B N : ℝ,1≤C ∧ 1≤B ∧ 1≤N ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s S t T a b L R o step x D : ℝ),0<t → t≤T → T≤S → 0<D →
      L≤R → 0<s-h-4*r^4 → a+(5*h+S)*M<L-M*S → R+M*S<b-(5*h+S)*M →
      let H := fun τ => physicalKSGalileanHeight φ hφ p epoch (s+τ)
      let radius := D/(8*M)
      let A := radius/h
      let k := Real.sqrt (N*V^(2-κ/500)/h)
      let ρ := k*Real.sqrt t
      let δ := h*ρ
      let travel := (h+8*t)*ρ
      (∀ u∈Icc (s-h-4*r^4) (s+S),∀ y∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch u y|≤M) →
      Icc (x-radius) (x+radius)⊆Ioo (a+7*h*M) (b-7*h*M) →
      T-t≤D/(8*C*M^2) → D≤H T x-twoFootEnvelopeIn (H T) h a b x →
      B*V^(2-κ/500)/A≤A/4 → 6*ρ≤A →
      L≤x-h*M-δ-M*t → x+h*M+δ+M*t≤R →
      δ+travel<h*A/4 → δ+travel≤(A/2)*(T-t) →
      ∀ Y : ℤ→ℝ→ℝ,
      (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
        (∀ τ∈Icc 0 S,∀ u∈Icc 0 S,|Y i τ-Y i u|≤M*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h S (Y i)) →
      ∃ z,|z-x|≤h*M ∧ (∃ l∈Icc a b,∃ f∈Icc a b,l<x-radius ∧ x+radius<f ∧
        (∀ y∈Icc a b,shallowForesightAction (H T) h z l≤shallowForesightAction (H T) h z y) ∧
        ∀ y∈Icc a b,shallowForesightAction (H T) h z f≤shallowForesightAction (H T) h z y) ∧
        ∃ α∈Icc L R,∃ β∈Icc L R,t*A≤β-α ∧ ∀ i : ℤ,o+i*step∈Ioo α β → Y i T=z := by
  obtain ⟨C,B,hC,hB,history⟩ := reverse_joint_local_physical_strong_track hk h1 hj
  obtain ⟨N,hN,source⟩ := reverse_joint_local_physical_long_short hk h1 hj
  refine ⟨C,B,N,hC,hB,hN,?_⟩
  filter_upwards [history,source,reverse_joint_local_short_foot_powers hk h1 hj] with V trackV sourceV power
  intro r h M φ hφ p epoch s S t T a b L R o step x D tp tT TS Dp LR past low high H radius A k ρ δ travel cap room duration deep mid noise left right short clock Y marks
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mp : 0<M := me ▸ vp
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have sp := tp.trans_le (tT.trans TS)
  have mS := mul_nonneg mp.le sp.le
  have margin : 0≤(5*h+S)*M := mul_nonneg (by positivity) mp.le
  have ab : a≤b := by linarith only [low,high,mS,LR,margin]
  have belt : Icc (L-M*S) (R+M*S)⊆Icc a b := by apply Icc_subset_Icc <;> linarith only [low,high,margin]
  have Rp : 0<radius := div_pos Dp (by positivity)
  have Ap := div_pos Rp hp
  have early : 0<s+t-h-4*r^4 := by linarith only [past,tp]
  have dur : s+T-(s+t)≤D/(8*C*M^2) := by rwa [add_sub_add_left_eq_sub]
  obtain ⟨Z,⟨J,zL⟩,atTime,aeZ⟩ := trackV φ hφ p epoch (s+t) (s+T) a b x D
    (by linarith only [tT]) ab Dp early (fun u hu y hy => cap u
      ⟨by linarith only [hu.1,tp],by linarith only [hu.2,TS]⟩ y hy) room dur deep
  let X := fun u => Z (s+u)
  have shifted := reverse_joint_local_track_time_shift (physicalKSGalileanHeight φ hφ p epoch) Z (s:=s) (t:=t) (T:=T) (a:=a) (b:=b) (h:=h) (A:=A) J zL (by
    filter_upwards [aeZ] with τ hit
    obtain ⟨l,hl,f,hf,_,_,lm,fm,strong,el,ef,middle⟩ := hit
    refine ⟨l,hl,f,hf,lm,fm,?_,?_⟩
    · simpa only [el,ef] using strong.le
    · rw [←el,←ef]; exact middle.trans mid)
  obtain ⟨near,l,hl,f,hf,lx,xf,lm,fm⟩ := atTime (s+t) ⟨le_rfl,by linarith only [tT]⟩
  obtain ⟨tnear,tfeet⟩ := atTime (s+T) ⟨by linarith only [tT],le_rfl⟩
  refine ⟨X T,tnear,tfeet,?_⟩
  obtain ⟨hc,lip⟩ := reverse_joint_local_parent_height φ hφ p epoch rp small start
    (fun u hu y hy => cap u ⟨by linarith only [hu.1,hp],hu.2⟩ y hy)
  have ep := mul_pos (zero_lt_one.trans_le hN) (Real.rpow_pos_of_pos vp (2-κ/500))
  have kp := Real.sqrt_pos.mpr (div_pos ep hp)
  have eq : h*k^2=N*V^(2-κ/500) := by dsimp only [k]; rw [Real.sq_sqrt (div_pos ep hp).le]; field_simp
  have close (u : ℝ) (hu : u∈Icc 0 S) (up : 0<u) (y : ℝ) (hy : y∈Icc (L-M*S) (R+M*S)) :
      |finiteProtectedHLValue (H u) a b h y-finiteProtectedHLValue (H 0) a b (h+u) y|≤h*k^2*u := by
    have m := mul_le_mul_of_nonneg_right hu.2 mp.le
    have inner : y∈Ioo (a+(5*h+u)*M) (b-(5*h+u)*M) := by constructor <;> nlinarith only [low,high,hy.1,hy.2,m]
    rw [eq]; simpa only [H,add_zero] using sourceV φ hφ p epoch s u a b y up past inner
      (fun τ hτ z hz => cap τ ⟨hτ.1,by linarith only [hτ.2,hu.2]⟩ z hz)
  have jump : 2*A≤(X t-l)/h-(X t-f)/h := by dsimp only [A]; field_simp [hp.ne']; linarith only [lx,xf]
  have left' : L≤X t-δ-M*t := by change |X t-x|≤h*M at near; linarith only [left,(abs_le.mp near).1]
  have right' : X t+δ+M*t≤R := by change |X t-x|≤h*M at near; linarith only [right,(abs_le.mp near).2]
  have slice (u : ℝ) (hu : u∈Icc 0 S) : ContinuousOn (H u) (Icc a b) :=
    (show LipschitzOnWith ⟨M,mp.le⟩ (H u) (Icc a b) from LipschitzOnWith.of_dist_le_mul (lip u hu)).continuousOn
  exact reverse_joint_local_grid_maturity H Y X (a:=a) (b:=b) (h:=h) (S:=S) (T:=T) (t:=t) (k:=k) (o:=o) (s:=step) (L:=L) (R:=R) (l:=l) (f:=f) (M:=M) (A:=A) (W:=h*A/4) ab hp tp tT TS kp mp.le Ap belt
    slice
    (lip 0 ⟨le_rfl,sp.le⟩) close marks J shifted.1 shifted.2 hl hf lm fm jump left' right' noise short le_rfl clock

end KS.Stability




