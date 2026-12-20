import KS.Stability.Estimates.PiecewisePhysicalDavies
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each contribution is the curvature and mass integral of an actual
clamped trajectory, with the physical observation unchanged at knots. -/
inductive PhysicalDissipation (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (M : ℝ) (L R : ℝ → ℝ) (o u κ k : ℝ) : ℝ → ℝ → CellL2 → CellL2 → ℝ → Prop
  | leaf {a : ℝ} (T : ℝ≥0) (l w v e : ℝ) (f : CellL2)
      (W : ClampedEvolution φ hφ a (affineWall T l v) (affineWall T w e) v e M f)
      (hl : ∀ t : TimeInterval T,affineWall T l v t=L (a+t.val))
      (hw : ∀ t : TimeInterval T,affineWall T w e t=R (a+t.val)-L (a+t.val)) :
      PhysicalDissipation φ hφ M L R o u κ k a (a+T.val) f (W.path (terminalTime T))
        (∫ r in (0:ℝ)..T.val,(affineWall T w e (projIcc 0 T.val T.property r))⁻¹^4*
          ‖affineTiltCurvature W (κ*(l-(o+u*a))) (κ*(v-u)) (κ*w) (κ*e) r‖^2+
          k^4*‖affineTiltState W (κ*(l-(o+u*a))) (κ*(v-u)) (κ*w) (κ*e) r‖^2)
  | join {a c b : ℝ} {f g h : CellL2} {I J : ℝ} :
      PhysicalDissipation φ hφ M L R o u κ k a c f g I →
      PhysicalDissipation φ hφ M L R o u κ k c b g h J →
      PhysicalDissipation φ hφ M L R o u κ k a b f h (I+J)
theorem piecewise_physical_dissipation {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp} (flow : WallFlow φ hφ M L R a b S)
    (o u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (ha : 0<a)
    (hw : ∀ t∈Icc a b,L t<R t)
    (hU : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t), |physicalKSHeightSlope φ hφ t x-u|≤k^3)
    (f : CellL2) :
    ∃ I : ℝ,PhysicalDissipation φ hφ M L R o u κ k a b f (S f) I ∧ 0≤I ∧
      ‖wallObservation L R o u κ b (S f)‖^2+I≤
      ‖wallObservation L R o u κ a f‖^2*Real.exp (129*k^4*(b-a)) := by
  induction flow generalizing f with
  | @leaf a b hab p v q e hL hR S Hid =>
    let T : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
    let l₀ := p+v*a
    let d₀ := q+e*a-l₀
    let l := affineWall T l₀ v
    let d := affineWall T d₀ (e-v)
    have hl : wallLine (T := T) a p v=l := by
      ext t
      change p+v*(a+t.val)=p+v*a+v*t.val
      ring
    have hr : wallLine (T := T) a q e-wallLine (T := T) a p v=d := by
      ext t
      change (q+e*(a+t.val))-(p+v*(a+t.val))=q+e*a-(p+v*a)+(e-v)*t.val
      ring
    have H := Hid f
    change Nonempty (ClampedEvolution φ hφ a (wallLine (T := T) a p v)
      (wallLine (T := T) a q e-wallLine (T := T) a p v) v (e-v) M f) ∧ _ at H
    rw [hr,hl] at H
    obtain ⟨⟨W⟩,ident⟩ := H
    have ht (t : TimeInterval T) : a+t.val∈Icc a b := ⟨le_add_of_nonneg_right t.property.1,
      by linarith only [show t.val≤b-a from t.property.2]⟩
    have leq (t : TimeInterval T) : l t=L (a+t.val) := by
      rw [hL _ (ht t)]; change p+v*a+v*t.val=_; ring
    have deq (t : TimeInterval T) : d t=R (a+t.val)-L (a+t.val) := by
      rw [hR _ (ht t),hL _ (ht t)]
      change q+e*a-(p+v*a)+(e-v)*t.val=_; ring
    have hp (t : TimeInterval T) : 0<d t := (deq t) ▸ sub_pos.mpr (hw _ (ht t))
    have cap (t : TimeInterval T) (y : Icc (0:ℝ) 1) :
        |physicalKSHeightSlope φ hφ (a+t.val) (l t+d t*y.val)-u|≤k^3 := by
      apply hU _ (ht t)
      refine ⟨?_,?_⟩
      · rw [← leq]; exact le_add_of_nonneg_right (mul_nonneg (hp t).le y.property.1)
      · have hy := mul_le_mul_of_nonneg_left y.property.2 (hp t).le
        rw [mul_one] at hy
        linarith only [hy,leq t,deq t]
    let t₁ := terminalTime T
    let A := κ*(l₀-(o+u*a))
    let B := κ*(v-u)
    let C := κ*d₀
    let D := κ*(e-v)
    have HG := actual_physical_tilt_reserved W ha hp (o+u*a) u κ k hk hκ cap T.val ⟨T.property,le_rfl⟩
    have disp : 0≤∫ r in (0:ℝ)..T.val,
        (d (projIcc 0 T.val T.property r))⁻¹^4*‖affineTiltCurvature W A B C D r‖^2+
          k^4*‖affineTiltState W A B C D r‖^2 :=
      intervalIntegral.integral_nonneg T.property (fun _ _ => by positivity)
    have hend : projIcc 0 T.val T.property T.val=t₁ := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
    have endval := (affine_tilt_factor W A B C D T.val).1
    change affineTiltState W A B C D T.val=Real.exp (A+B*(projIcc 0 T.val T.property T.val).val) •
      cellExp (C+D*(projIcc 0 T.val T.property T.val).val) (W.path (projIcc 0 T.val T.property T.val)) at endval
    rw [hend] at endval
    have eqL₀ := hL a ⟨le_rfl,hab⟩
    have eqR₀ := hR a ⟨le_rfl,hab⟩
    have eqL₁ := hL b ⟨hab,le_rfl⟩
    have eqR₁ := hR b ⟨hab,le_rfl⟩
    have leftval : affineTiltState W A B C D T.val=wallObservation L R o u κ b (S f) := by
      rw [endval,ident W]
      unfold wallObservation
      rw [eqR₁,eqL₁]
      change Real.exp (κ*(p+v*a-(o+u*a))+κ*(v-u)*(b-a)) •
        cellExp (κ*(q+e*a-(p+v*a))+κ*(e-v)*(b-a)) (W.path t₁)=_
      congr 2 <;> ring
    have startval : Real.exp A • cellExp C f=wallObservation L R o u κ a f := by
      unfold wallObservation
      rw [eqL₀,eqR₀]
      change Real.exp (κ*(p+v*a-(o+u*a))) • cellExp _ f=_
      rw [show κ*(p+v*a-(o+u*a))=κ*(p+v*a-o-u*a) by ring]
    let I := ∫ r in (0:ℝ)..T.val,(d (projIcc 0 T.val T.property r))⁻¹^4*‖affineTiltCurvature W A B C D r‖^2+
      k^4*‖affineTiltState W A B C D r‖^2
    refine ⟨I,?_,disp,?_⟩
    · have hTr := PhysicalDissipation.leaf (φ := φ) (hφ := hφ) (M := M) (L := L) (R := R)
        (o := o) (u := u) (κ := κ) (k := k) T l₀ d₀ v (e-v) f W leq deq
      have hTime : a+T.val=b := by change a+(b-a)=b; ring
      have hEnd : W.path (terminalTime T)=S f := (ident W).symm
      rw [hTime,hEnd] at hTr
      exact hTr
    · change ‖affineTiltState W A B C D T.val‖^2+I≤‖Real.exp A • cellExp C f‖^2*Real.exp (129*k^4*T.val) at HG
      rw [leftval,startval] at HG
      exact HG
  | @join a b c S Q first second IH JH =>
    have ord {x y : ℝ} {A : WallOp} (H : WallFlow φ hφ M L R x y A) : x≤y := by
      induction H with
      | leaf hab => exact hab
      | join _ _ ih jh => exact ih.trans jh
    have I : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (ord second)
    have J : Icc c b ⊆ Icc a b := Icc_subset_Icc_left (ord first)
    obtain ⟨I₁,hI₁,h₁,H⟩ := IH ha (fun _ t => hw _ (I t)) (fun _ t => hU _ (I t)) f
    obtain ⟨I₂,hI₂,h₂,K⟩ := JH (ha.trans_le (ord first)) (fun _ t => hw _ (J t)) (fun _ t => hU _ (J t)) (S f)
    refine ⟨I₁+I₂,.join hI₁ hI₂,add_nonneg h₁ h₂,?_⟩
    let growth₁ := Real.exp (129*k^4*(c-a))
    let growth₂ := Real.exp (129*k^4*(b-c))
    have step : 1≤growth₂ := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr (ord second)))
    have shift := mul_le_mul_of_nonneg_right H (zero_le_one.trans step)
    have reserve := mul_le_mul_of_nonneg_left step h₁
    have chain : growth₁*growth₂=Real.exp (129*k^4*(b-a)) := by
      rw [← Real.exp_add]; congr 1; ring
    change ‖wallObservation L R o u κ b (Q (S f))‖^2+I₂≤‖wallObservation L R o u κ c (S f)‖^2*growth₂ at K
    rw [← chain]
    change ‖wallObservation L R o u κ b (Q (S f))‖^2+(I₁+I₂)≤
      ‖wallObservation L R o u κ a f‖^2*(growth₁*growth₂)
    dsimp only [growth₁,growth₂] at *
    nlinarith only [K,shift,reserve]
end KS.Stability