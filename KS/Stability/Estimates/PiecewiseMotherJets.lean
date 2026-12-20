import KS.Stability.PhysicalSpace.MotherLeafReserve
import KS.Stability.Estimates.CanonicalClampedAdjoint
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
inductive PiecewiseMotherJets (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M : ℝ)
    (L R : ℝ → ℝ) (o₁ o₂ u κ k : ℝ) : ℝ → ℝ → CellL2 → CellL2 → ℝ → Prop
  | leaf {a : ℝ} (T : ℝ≥0) (l w v e : ℝ) (g : CellL2)
      (V : ReverseClampedEvolution φ hφ a (affineWall T l v) (affineWall T w e) v e M g)
      (hl : ∀ t : TimeInterval T,affineWall T l v t=L (a+t.val))
      (hw : ∀ t : TimeInterval T,affineWall T w e t=R (a+t.val)-L (a+t.val)) :
      PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k a (a+T.val) g (V.physicalPath (initialTime T))
        (physicalMotherIntegral V o₁ o₂ u κ k)
  | join {a c b : ℝ} {f g h : CellL2} {I J : ℝ} :
      PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k a c h f I →
      PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k c b g h J →
      PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k a b g f (I+J)
theorem piecewise_mother_reserve {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp} (flow : WallFlow φ hφ M L R a b S)
    (o₁ o₂ u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (ha : 0<a)
    (hw : ∀ t∈Icc a b,L t<R t)
    (hU : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t), |physicalKSHeightSlope φ hφ t x-u|≤k^3)
    (hM : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t),deriv (physicalKSHeightSlope φ hφ t) x≤M) (g : CellL2) :
    ∃ J : ℝ,PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k a b g (ContinuousLinearMap.adjoint S g) J ∧
      0≤J ∧ motherEndpointEnergy L R o₁ o₂ u κ a (ContinuousLinearMap.adjoint S g)+J/78≤
        motherEndpointEnergy L R o₁ o₂ u κ b g*Real.exp (129*k^4*(b-a)) := by
  induction flow generalizing g with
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
    have gCap (t : TimeInterval T) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : deriv (physicalKSHeightSlope φ hφ (a+t.val)) (l t+d t*y)≤M := by
      apply hM _ (ht t)
      rw [←leq]
      have h := mul_le_mul_of_nonneg_left hy.2 (hp t).le
      rw [mul_one] at h
      exact ⟨le_add_of_nonneg_right (mul_nonneg (hp t).le hy.1),by linarith only [h,leq t,deq t]⟩
    obtain ⟨V⟩ := reverse_clamped_energy_solution φ hφ a ha l d hp v (e-v) M gCap g
    have same : ContinuousLinearMap.adjoint S g=V.physicalPath (initialTime T) := by
      apply ext_inner_left ℝ
      intro f
      have H := Hid f
      change Nonempty (ClampedEvolution φ hφ a (wallLine (T := T) a p v)
        (wallLine (T := T) a q e-wallLine (T := T) a p v) v (e-v) M f) ∧ _ at H
      rw [hr,hl] at H
      obtain ⟨⟨W⟩,ident⟩ := H
      rw [ContinuousLinearMap.adjoint_inner_right,ident W]
      exact actual_clamped_pair_conserved φ hφ a ha l d hp v (e-v) M f g W V
    have time : a+T.val=b := by change a+(b-a)=b; ring
    have startL := leq (initialTime T)
    have startR := deq (initialTime T)
    change l₀+v*0=L (a+0) at startL
    change d₀+(e-v)*0=R (a+0)-L (a+0) at startR
    simp only [mul_zero,add_zero] at startL startR
    have H := physical_mother_leaf_reserve V L R ha startL.symm startR.symm
      (leq (terminalTime T)).symm (deq (terminalTime T)).symm hp o₁ o₂ u κ k hk hκ cap
    let J := physicalMotherIntegral V o₁ o₂ u κ k
    have cert := PiecewiseMotherJets.leaf (φ := φ) (hφ := hφ) (M := M) (L := L) (R := R)
      (o₁ := o₁) (o₂ := o₂) (u := u) (κ := κ) (k := k) T l₀ d₀ v (e-v) g V leq deq
    rw [time] at cert H
    rw [same]
    exact ⟨J,cert,integral_nonneg (fun _ => sq_nonneg _),H⟩
  | @join a b c S Q first second IH JH =>
    have ord {x y : ℝ} {A : WallOp} (H : WallFlow φ hφ M L R x y A) : x≤y := by
      induction H with
      | leaf hab => exact hab
      | join _ _ ih jh => exact ih.trans jh
    have I : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (ord second)
    have J : Icc c b ⊆ Icc a b := Icc_subset_Icc_left (ord first)
    let h := ContinuousLinearMap.adjoint Q g
    obtain ⟨Y,hY,hy,K⟩ := JH (ha.trans_le (ord first)) (fun _ t => hw _ (J t)) (fun _ t => hU _ (J t)) (fun _ t => hM _ (J t)) g
    obtain ⟨X,hX,hx,H⟩ := IH ha (fun _ t => hw _ (I t)) (fun _ t => hU _ (I t)) (fun _ t => hM _ (I t)) h
    rw [ContinuousLinearMap.adjoint_comp]
    refine ⟨X+Y,.join hX hY,add_nonneg hx hy,?_⟩
    let g₁ := Real.exp (129*k^4*(c-a))
    let g₂ := Real.exp (129*k^4*(b-c))
    have step : 1≤g₁ := Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr (ord first)))
    have shift := mul_le_mul_of_nonneg_right K (zero_le_one.trans step)
    have keep := mul_le_mul_of_nonneg_left step hy
    have expJoin : g₂*g₁=Real.exp (129*k^4*(b-a)) := by rw [←Real.exp_add]; congr 1; ring
    rw [←expJoin]
    change motherEndpointEnergy L R o₁ o₂ u κ a (ContinuousLinearMap.adjoint S h)+(X+Y)/78≤
      motherEndpointEnergy L R o₁ o₂ u κ b g*(g₂*g₁)
    dsimp only [g₁,g₂,h] at *
    nlinarith only [H,shift,keep]
end KS.Stability