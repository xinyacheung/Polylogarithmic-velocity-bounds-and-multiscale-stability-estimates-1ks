import KS.Stability.SeparatedScales.ReceiverShockSlope
import KS.Stability.SeparatedScales.ReceiverHeightTime
import KS.Stability.Reverse.JointLocalPhysicalLongShort
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

structure ReceiverEdgeFields {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (p epoch s a b h S L R V P : ℝ) : Prop where
  positive : 0<s
  space : a≤b
  joint : ContinuousOn (Function.uncurry (fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u))) (Icc 0 S ×ˢ Icc a b)
  heightTime : ∃ K : ℝ≥0,∀ x∈Icc a b,LipschitzOnWith K (fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u) x) (Icc 0 S)
  heightSpace : ∀ u∈Icc 0 S,∀ x∈Icc a b,∀ y∈Icc a b,
    |physicalKSGalileanHeight φ hφ p epoch (s+u) x-physicalKSGalileanHeight φ hφ p epoch (s+u) y|≤V*|x-y|
  cap : ∀ u∈Icc 0 S,∀ x∈Ioo a b,|physicalKSGalileanVelocity φ hφ p epoch (s+u) x|≤V
  interior : ∀ x∈Icc (L-V*S) (R+V*S),x∈Ioo (a+2*h*V) (b-2*h*V)
  shortLong : ∀ u∈Ioc 0 S,∀ x∈Icc (L-V*S) (R+V*S),
    |finiteProtectedHLValue (physicalKSGalileanHeight φ hφ p epoch (s+u)) a b h x-
      finiteProtectedHLValue (physicalKSGalileanHeight φ hφ p epoch s) a b (h+u) x|≤P*u
  source : ∀ u∈Icc 0 S,∀ x∈Icc (L-V*S) (R+V*S),∀ f,
    receiverMinimizer (physicalKSGalileanHeight φ hφ p epoch (s+u)) a b h x f →
    |physicalKSHeightLinearTerm φ hφ (s+u) (f+p*(s+u-epoch))|≤P

/-- All edge data, including the individual source price at each true
minimizer, come from one actual receiver room at the macro endpoint. -/
theorem separated_scale_receiver_edge_fields :
    ∃ B≥(1:ℝ),∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T₀:=h*V^((1/2:ℝ)/3000)
    let S:=2*T₀
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d → ∀ p : HLProtectedReceiver φ hφ V d α,
      ∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
      let j:=p.layer
      let A:=j.age
      ReceiverEdgeFields (φ:=φ) (hφ:=hφ) j.speed j.epoch (t-S) j.u j.v h S (j.u+2*A*V) (j.v-2*A*V) V (B*V^(2-1/1000:ℝ)) := by
  obtain ⟨B,hB,source⟩:=reverse_joint_local_short_foot_source (κ:=1/2) (j:=3/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,hC,cmp⟩:=reverse_joint_local_physical_long_short (κ:=1/2) (j:=3/4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B C,hB.trans (le_max_left ..),?_⟩
  filter_upwards [source,cmp,separated_scale_receiver_powers] with V foot compared pars
  intro r h T₀ S φ hφ d α d1 p t ht x hx j A
  obtain ⟨V1,hp,hs,Tp,Ts,_⟩:=pars
  change 0<h at hp
  change h≤1/16 at hs
  change 0<T₀ at Tp
  change T₀≤1/16 at Ts
  have vp:=zero_lt_one.trans_le V1
  have rp : 0<r:=Real.rpow_pos_of_pos vp _
  have small : r^2≤1:=pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have me : (r^3)⁻¹=V := by dsimp only [r];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le];norm_num;rw [Real.rpow_neg_one,inv_inv]
  change ∀ φ hφ p epoch a t l u f,_ at foot
  change ∀ φ hφ p epoch s T l u X,_ at compared
  have native : ((V^(-(1/3:ℝ)))^3)⁻¹=V:=me
  have natH : (V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)=h:=rfl
  simp only [native,natH,show (1/2:ℝ)/500=1/1000 by norm_num] at foot compared
  have A1 : 1≤A:=by change 1≤p.layer.age;rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  have av:=mul_nonneg (zero_le_one.trans A1) vp.le
  let s:=t-S
  let L:=j.u+2*A*V
  let R:=j.v-2*A*V
  obtain ⟨old,_,_,inner,cap⟩:=p.room t ht x hx
  change 0<t-A-4*r^4 at old
  change x-j.speed*(t-j.epoch)∈Ioo (j.u+8*A*V) (j.v-8*A*V) at inner
  have ab : j.u≤j.v:=by linarith only [inner.1,inner.2,av]
  have early : 0<s-h-4*r^4:=by dsimp only [s,S];linarith only [old,hs,Ts,A1]
  have early' : 0<s-4*r^4:=by linarith only [early,hp]
  have sp : 0<s:=by linarith only [early',pow_nonneg rp.le 4]
  have c (z : ℝ) (hz : z∈Icc (s-h-4*r^4) (s+S)) (y : ℝ) (hy : y∈Icc (j.u-8*r) (j.v+8*r)) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch z y|≤V := by
    apply cap z _ y hy
    change z∈Icc (t-A-4*r^4) t
    change z∈Icc (t-2*T₀-h-4*r^4) (t-2*T₀+2*T₀) at hz
    exact ⟨by linarith only [hz.1,hs,Ts,A1],by linarith only [hz.2]⟩
  have cm (z : ℝ) (hz : z∈Icc (s-4*r^4) (s+S)) (y : ℝ) (hy : y∈Icc (j.u-8*r) (j.v+8*r)) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch z y|≤(r^3)⁻¹ := by rw [me];exact c z ⟨by linarith only [hz.1,hp],hz.2⟩ y hy
  obtain ⟨joint,spaces⟩:=reverse_joint_local_parent_height φ hφ j.speed j.epoch rp small early' cm
  have clock:=separated_scale_receiver_height_time φ hφ j.speed j.epoch rp small early' cm
  change ∀ u∈Icc 0 S,∀ y∈Icc j.u j.v,∀ z∈Icc j.u j.v,_≤(r^3)⁻¹*|y-z| at spaces
  rw [me] at spaces
  have inside (y : ℝ) (hy : y∈Icc (L-V*S) (R+V*S)) :
      y∈Ioo (j.u+(5*h+S)*V) (j.v-(5*h+S)*V) := by
    have size : 5*h+2*S<2*A:=by dsimp only [S];linarith only [hs,Ts,A1]
    have room:=mul_lt_mul_of_pos_right size vp
    dsimp only [L,R] at hy;constructor <;> nlinarith only [room,hy.1,hy.2]
  have Sp : 0<S:=mul_pos (by norm_num) Tp
  have hV:=mul_pos hp vp
  have sv:=mul_pos Sp vp
  have vE:=Real.rpow_nonneg vp.le (2-1/1000:ℝ)
  refine ⟨sp,ab,joint,clock,spaces,?_,?_,?_,?_⟩
  · intro u hu y hy;apply c (s+u) _ y _ <;> constructor <;> linarith only [hu.1,hu.2,hy.1,hy.2,hp,rp,pow_nonneg rp.le 4]
  · intro y hy;have iy:=inside y hy;constructor <;> nlinarith only [iy.1,iy.2,hV,sv]
  · intro u hu y hy
    have iy:=inside y hy
    have us:=mul_le_mul_of_nonneg_right hu.2 vp.le
    have raw:=compared φ hφ j.speed j.epoch s u j.u j.v y hu.1 early
      (by constructor <;> nlinarith only [iy.1,iy.2,us])
      (fun z hz=>c z ⟨hz.1,by linarith only [hz.2,hu.2]⟩)
    exact raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right B C) vE) hu.1.le)
  · intro u hu y hy f best
    have iy:=inside y hy
    have yc : y∈Icc j.u j.v:=by constructor <;> nlinarith only [iy.1,iy.2,hV,sv]
    have dist:=reverse_joint_local_marker_speed_cap _ hp vp.le yc best.1 (spaces u hu) best.2
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at dist
    have fi : f∈Ioo (j.u+4*h*V) (j.v-4*h*V) := by
      constructor <;> nlinarith only [iy.1,iy.2,(abs_le.mp dist).1,(abs_le.mp dist).2,sv]
    have raw:=foot φ hφ j.speed j.epoch (s-h) (s+u) j.u j.v f (by linarith only [hu.1]) early fi
      (fun z hz=>c z ⟨hz.1,by linarith only [hz.2,hu.2]⟩) ⟨_,reverse_joint_local_short_support _ hp le_rfl best.2⟩
    exact raw.trans (mul_le_mul_of_nonneg_right (le_max_left B C) vE)

end KS.Stability
