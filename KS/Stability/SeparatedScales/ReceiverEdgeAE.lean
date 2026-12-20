import KS.Stability.SeparatedScales.ReceiverEdgeFields
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- Both edge hypotheses of the native encounter clock follow, on the
same exceptional-null-set, from the physical parent data. -/
theorem separated_scale_receiver_edge_ae {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {p epoch s a b h S L R V P T A W : ℝ} (F : ReceiverEdgeFields (φ:=φ) (hφ:=hφ) p epoch s a b h S L R V P)
    (hp : 0<h) (tp : 0<T) (tS : T≤S) (vp : 0≤V) (pp : 0<P) (ap : 0<A)
    (margin : W/T+6*Real.sqrt (P*S/h)+P/A≤A/2)
    (X Y : ℝ→ℝ) (Kx Ky : ℝ≥0) (xl : LipschitzWith Kx X) (yl : LipschitzWith Ky Y) :
    let H:=fun u=>physicalKSGalileanHeight φ hφ p epoch (s+u)
    let strong:=receiverStrongFeet H T S a b h (2*h*A)
    let D:=fun u=>Y u-X u
    let μ:=(volume : Measure ℝ).restrict (Ioc T S)
    actualFiniteMarkerVelocity H a b h S X → actualFiniteMarkerVelocity H a b h S Y →
    (∀ u∈Icc T S,X u∈Icc (L-V*S) (R+V*S) ∧ Y u∈Icc (L-V*S) (R+V*S) ∧ X u≤Y u) →
    ∀ᵐ u ∂μ,deriv D u≤D u/T+6*Real.sqrt (P*S/h) ∧
      ((strong u (X u) ∨ strong u (Y u)) → 0<D u → D u<W → deriv D u≤ -(A/2)) := by
  intro H strong D μ xv yv loc
  have sp:=tp.trans_le tS
  have sub : Icc T S⊆Icc 0 S:=Icc_subset_Icc tp.le le_rfl
  have hc (u : ℝ) (ut : u∈Icc 0 S) : ContinuousOn (H u) (Icc a b) :=
    (show LipschitzOnWith ⟨V,vp⟩ (H u) (Icc a b) from LipschitzOnWith.of_dist_le_mul (F.heightSpace u ut)).continuousOn
  obtain ⟨K,clock⟩:=F.heightTime
  have bounds (l r x : ℝ) (hx : x∈Icc l r) : |x|≤|l|+|r|:=by
    apply abs_le.mpr;constructor <;> linarith only [hx.1,hx.2,neg_abs_le l,le_abs_self r,abs_nonneg l,abs_nonneg r]
  have Dpath (Z : ℝ→ℝ) (Kz : ℝ≥0) (zl : LipschitzWith Kz Z)
      (room : ∀ u∈Icc T S,Z u∈Icc (L-V*S) (R+V*S)) :
      ∀ᵐ u ∂μ,HasDerivAt Z (deriv Z u) u ∧
        HasDerivAt (fun t=>finiteProtectedHLValue (H t) a b h (Z t))
          (deriv (fun t=>finiteProtectedHLValue (H t) a b h (Z t)) u) u :=
    reverse_joint_local_action_path_ae H F.space hp (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (bounds a b) Z K Kz zl.lipschitzOnWith
      (fun u hu=>bounds _ _ _ (room u hu)) (fun u hu=>hc u (sub hu)) (fun x hx=>(clock x hx).mono sub)
  have xb:=ae_restrict_of_ae (s:=Ioc T S) (separated_scale_receiver_bracket H a b h S X xv)
  have yb:=ae_restrict_of_ae (s:=Ioc T S) (separated_scale_receiver_bracket H a b h S Y yv)
  filter_upwards [Dpath X Kx xl (fun u hu=>(loc u hu).1),Dpath Y Ky yl (fun u hu=>(loc u hu).2.1),
    xb,yb,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (s:=Ioc T S) (Measure.ae_ne (volume : Measure ℝ) S)]
    with u xD yD bx by' ut ne
  have ui:=Ioc_subset_Icc_self ut
  have ufull:=sub ui
  have up:=tp.trans ut.1
  obtain ⟨roomX,roomY,order⟩:=loc u ui
  by_cases xy : X u<Y u
  · have d : deriv D u=deriv Y u-deriv X u:=(yD.1.fun_sub xD.1).deriv
    have ep:=mul_pos pp sp
    have Lp:=add_pos hp up
    have compare (q : ℝ) (iq : q∈Icc (X u) (Y u)) :=
      (F.shortLong u ⟨up,ut.2⟩ q ⟨roomX.1.trans iq.1,iq.2.trans roomY.2⟩).trans (mul_le_mul_of_nonneg_left ut.2 pp.le)
    have raw:=separated_scale_receiver_edge_slopes (H u) (H 0) (A:=A) (e:=P/A) F.space hp Lp ep xy (hc u ufull)
      (hc 0 ⟨le_rfl,sp.le⟩) (by intro q hq; simpa only [H,add_zero] using compare q hq) (bx ufull) (by' ufull)
    have base := div_le_div_of_nonneg_left (sub_nonneg.mpr xy.le) tp (by linarith only [hp,ut.1] : T≤h+u)
    have mk (Z : ℝ→ℝ) (room : Z u∈Icc (L-V*S) (R+V*S)) (dx : HasDerivAt Z (deriv Z u) u)
        (df : HasDerivAt (fun t=>finiteProtectedHLValue (H t) a b h (Z t))
          (deriv (fun t=>finiteProtectedHLValue (H t) a b h (Z t)) u) u)
        (hs : strong u (Z u)) : receiverShockSlope (H u) a b h (Z u) (deriv Z u) A (P/A) := by
      obtain ⟨_,l,li,r,ri,span,lm,rm⟩:=hs
      exact separated_scale_receiver_shock_slope p epoch s u a b h V A P Z (add_pos F.positive up) hp vp ap pp.le
        (F.interior _ room) (F.cap u ufull) (F.heightSpace u ufull) (F.source u ufull _ room)
        dx df l r ⟨li,lm⟩ ⟨ri,rm⟩ span
    refine ⟨?_,?_⟩
    · change deriv D u≤(Y u-X u)/T+_
      rw [d];exact raw.1.trans (add_le_add_left base _)
    · intro event _ near
      have pay:=raw.2 (event.imp (mk X roomX xD.1 xD.2) (mk Y roomY yD.1 yD.2))
      change Y u-X u<W at near
      rw [d]
      linarith only [pay,base,div_le_div_of_nonneg_right near.le tp.le,margin]
  · have zero : D u=0:=sub_eq_zero.mpr (le_antisymm (not_lt.mp xy) order)
    have minAt : IsLocalMin D u := by
      filter_upwards [isOpen_Ioo.mem_nhds (show u∈Ioo T S from ⟨ut.1,lt_of_le_of_ne ut.2 ne⟩)] with v hv
      change D u≤Y v-X v;rw [zero];exact sub_nonneg.mpr (loc v (mem_Icc_of_Ioo hv)).2.2
    rw [minAt.deriv_eq_zero,zero,zero_div,zero_add];exact ⟨by positivity,by simp⟩

end KS.Stability
