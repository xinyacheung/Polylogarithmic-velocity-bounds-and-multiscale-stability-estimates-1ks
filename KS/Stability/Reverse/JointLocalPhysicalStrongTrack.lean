import KS.Stability.Reverse.JointLocalPhysicalShockHistory
import KS.Stability.Reverse.JointLocalActionPathAE
import KS.Stability.Reverse.JointLocalShortSupport
import KS.Stability.Reverse.JointLocalShortFootSource
import KS.Stability.DeepWings.ActualGalileanForesightSpeed
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- A terminal deep point gives one located strong trajectory whose
actual forward velocity is within the paid source fee of the two-foot
midpoint for a.e. time of the true past interval. -/
theorem reverse_joint_local_physical_strong_track {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ C B : ℝ,1≤C ∧ 1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x D : ℝ),a≤b → u≤v → 0<D → 0<a-h-4*r^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let U := physicalKSGalileanVelocity φ hφ p epoch
      let R := D/(8*M)
      let E := B*V^(2-κ/500)
      (∀ t∈Icc (a-h-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r), |U t y|≤M) →
      Icc (x-R) (x+R)⊆Ioo (u+7*h*M) (v-7*h*M) →
      b-a≤D/(8*C*M^2) → D≤H b x-twoFootEnvelopeIn (H b) h u v x →
      ∃ Z : ℝ→ℝ,(∃ J : ℝ≥0,LipschitzOnWith J Z (Icc a b)) ∧
        (∀ t∈Icc a b,|Z t-x|≤h*M ∧ ∃ l∈Icc u v,∃ f∈Icc u v,l<x-R ∧ x+R<f ∧
          (∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) y) ∧
          ∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) f≤shallowForesightAction (H t) h (Z t) y) ∧
        ∀ᵐ t ∂(volume.restrict (Ioc a b)),
          ∃ l∈Icc u v,∃ f∈Icc u v,l<x-R ∧ x+R<f ∧
          (∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) y) ∧
          (∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) f≤shallowForesightAction (H t) h (Z t) y) ∧
          (R/h<(U t l-U t f)/2) ∧ U t l=(Z t-l)/h ∧ U t f=(Z t-f)/h ∧
          |deriv Z t-(U t l+U t f)/2|≤E/(R/h) := by
  obtain ⟨C,hC,history⟩ := reverse_joint_local_physical_shock_history
  obtain ⟨B,hB,source⟩ := reverse_joint_local_short_foot_source hk h1 hj
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj] with V paid power
  intro r h M φ hφ p epoch a b u v x D ab uv Dp early H U R E cap room time depth
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mp : 0<M := me ▸ vp
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<a-4*r^4 := by linarith only [early,hp]
  have ap : 0<a := by linarith only [start,pow_nonneg rp.le 4]
  have hm := mul_nonneg hp.le mp.le
  have rp' : 0<R := div_pos Dp (by positivity)
  have xc := room (show x∈Icc (x-R) (x+R) from ⟨by linarith only [rp'],by linarith only [rp']⟩)
  have sub : Icc (x-R) (x+R)⊆Icc (u+4*h*M) (v-4*h*M) := by
    intro y hy; have c := room hy; constructor <;> nlinarith only [c.1,c.2,hm]
  obtain ⟨space,⟨K,timeLip⟩,Z,⟨J,zL⟩,feet⟩ := history φ hφ p epoch ab uv hp rp small Dp start
    (fun t ht y hy => cap t ⟨by linarith only [ht.1,hp],ht.2⟩ y hy) sub time depth
  refine ⟨Z,⟨J,zL⟩,feet,?_⟩
  have cont (t : ℝ) (ht : t∈Icc a b) : ContinuousOn (H t) (Icc u v) :=
    (show LipschitzOnWith ⟨M,mp.le⟩ (H t) (Icc u v) from LipschitzOnWith.of_dist_le_mul (space t ht)).continuousOn
  have diff := reverse_joint_local_action_path_ae H uv hp (add_nonneg (abs_nonneg x) hm)
    (add_nonneg (abs_nonneg u) (abs_nonneg v)) (by
      intro y hy; exact abs_le.mpr ⟨by linarith only [neg_abs_le u,hy.1,abs_nonneg v],
        by linarith only [le_abs_self v,hy.2,abs_nonneg u]⟩) Z K J zL (by
      intro t ht; have c := (feet t ht).1
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp c).1,neg_abs_le x],by linarith only [(abs_le.mp c).2,le_abs_self x]⟩) cont timeLip
  filter_upwards [diff,ae_restrict_mem measurableSet_Ioc] with t dz ht
  have ti := Ioc_subset_Icc_self ht
  have tp := ap.trans ht.1
  obtain ⟨near,l,hl,f,hf,lx,xf,lm,fm⟩ := feet t ti
  have zI : Z t∈Ioo (u+2*h*M) (v-2*h*M) := by constructor <;> nlinarith only [(abs_le.mp near).1,(abs_le.mp near).2,xc.1,xc.2,hm]
  have ucap (q : ℝ) (hq : q∈Ioo u v) := cap t ⟨by linarith only [ht.1,hp,pow_nonneg rp.le 4],ht.2⟩ q
    (show q∈Icc (u-8*r) (v+8*r) from ⟨by linarith only [hq.1,rp],by linarith only [hq.2,rp]⟩)
  have lock (q : ℝ) (hq : q∈Icc u v)
      (qm : ∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) q≤shallowForesightAction (H t) h (Z t) y) :=
    finiteProtectedHL_minimizer_lock hp mp.le zI (space t ti)
      (fun y _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t y tp) ucap hq qm
  let e := fun y => physicalKSHeightLinearTerm φ hφ t (y+p*(t-epoch))
  have cost (q : ℝ) (hq : q∈Icc u v)
      (qm : ∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) q≤shallowForesightAction (H t) h (Z t) y) : |e q|≤E := by
    have sb := reverse_joint_local_marker_speed_cap (H t) hp mp.le
      (show Z t∈Icc u v from ⟨by nlinarith only [zI.1,hm],by nlinarith only [zI.2,hm]⟩) hq (space t ti) qm
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at sb
    have inner : q∈Ioo (u+4*h*M) (v-4*h*M) := by
      constructor <;> nlinarith only [(abs_le.mp sb).1,(abs_le.mp sb).2,(abs_le.mp near).1,(abs_le.mp near).2,xc.1,xc.2,hm]
    exact paid φ hφ p epoch (a-h) t u v q (by linarith only [ht.1]) early inner
      (fun v hv => cap v ⟨hv.1,hv.2.trans ht.2⟩) ⟨_,reverse_joint_local_short_support (H t) hp le_rfl qm⟩
  have lf : l<f := by linarith only [lx,xf,rp']
  obtain ⟨positive,speed⟩ := actual_deep_wing_galilean_foresight_speed φ hφ p epoch tp hp mp.le Z dz.1 zI
    ucap (space t ti) hl hf lf lm fm dz.2
  have el := (lock l hl lm).2.1
  have ef := (lock f hf fm).2.1
  change U t l=(Z t-l)/h at el
  change U t f=(Z t-f)/h at ef
  have strong : R/h<(U t l-U t f)/2 := by rw [el,ef]; field_simp [hp.ne']; linarith only [lx,xf]
  refine ⟨l,hl,f,hf,lx,xf,lm,fm,strong,el,ef,?_⟩
  change deriv Z t=(U t l+U t f)/2+(e f-e l)/(U t l-U t f) at speed
  rw [speed,add_sub_cancel_left,abs_div,abs_of_pos positive]
  have e2 := (abs_sub _ _).trans (add_le_add (cost f hf fm) (cost l hl lm))
  have RA := div_pos rp' hp
  have en : 0≤E := (abs_nonneg _).trans (cost f hf fm)
  apply (div_le_div_of_nonneg_right e2 positive.le).trans
  apply (div_le_div_iff₀ positive RA).mpr
  nlinarith only [mul_le_mul_of_nonneg_left strong.le en]

end KS.Stability


