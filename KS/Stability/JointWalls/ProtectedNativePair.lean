import KS.Stability.JointWalls.ProtectedBranch
import KS.Stability.JointWalls.StoppedBlock
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem HLProtectedReceiver.true_velocity {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V d α : ℝ}
    (p : HLProtectedReceiver φ hφ V d α) (hV : 1≤V) {s x : ℝ}
    (hs : s∈Icc p.start p.finish) (loc : |x-p.center s|≤3*p.width) :
    |physicalKSHeightSlope φ hφ s x-p.layer.speed|≤V := by
  have W0 : 0≤p.width:=by linarith only [loc,abs_nonneg (x-p.center s)]
  have vv:=mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hV) d) (zero_le_one.trans hV)
  have past:=p.foot s hs x (by nlinarith only [loc,W0,vv])
  have now:=past.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
  simpa only [mul_zero,add_zero] using now

/-- All surviving true shallow and deep windows give the same native
clamped-pair interface. Both child and mother chart speeds are bounded
by twice the current protected amplitude; no extra per-child slope datum
is needed. -/
theorem joint_wall_protected_native_pair {m : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V d α : ℝ}
    (p : HLProtectedReceiver φ hφ V d α) (hV : 1≤V)
    (L D : Fin m → ℝ → ℝ) (mother child : Fin m) (b base u κ ct cx k : ℝ) (i : ℤ)
    (tp : 0<ct) (econ : 2064*ct≤cx) (kp : 1≤k) (cube : k^3=2*V) (drift : |u-p.layer.speed|≤V) :
    let j:=p.layer
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let ℓ:=W/4
    let a:=b-T
    let G:=base+(i:ℝ)*ℓ+ℓ/2+j.speed*b
    let cen:=fun s=>G+u*(s-b)
    1≤W → Icc a b⊆Icc p.start p.finish →
    (∀ s∈Icc a b,0≤D mother s ∧ 0≤D child s) →
    (∀ s∈Icc a b,∀ x∈Icc (L mother s) (L mother s+D mother s), |x-p.center s|≤3*p.width) →
    (∀ s∈Icc a b,L child s=max (L mother s) (cen s-3*W) ∧
      L child s+D child s=min (L mother s+D mother s) (cen s+3*W)) →
    ∃ Q : StoppedGridPair φ hφ L D mother a b base j.speed ℓ k i,Q.child=child ∧ Q.u=u ∧ Q.W=W := by
  intro j T W ℓ a G cen wp time width physical chart
  have vp:=zero_lt_one.trans_le hV
  have σ0:=Real.rpow_pos_of_pos vp (-κ)
  have tpos : 0<T:=mul_pos (mul_pos tp j.hAge) σ0
  have span : b-a=T:=by dsimp only [a];ring
  have num : 2064*V*T≤W:=by
    have H:=mul_le_mul_of_nonneg_right econ (mul_pos (mul_pos j.hAge vp) σ0).le
    dsimp only [T,W]
    rw [sub_eq_add_neg,Real.rpow_add vp,Real.rpow_one]
    nlinarith only [H]
  have move : |u-j.speed| *(b-a)≤W/4:=by rw [span];nlinarith only [num,mul_le_mul_of_nonneg_right drift tpos.le,mul_nonneg vp.le tpos.le]
  have age : 1032*k^4*(b-a)≤k*W:=by
    rw [span,show k^4=k*(2*V) by rw [pow_succ,cube];ring]
    nlinarith only [mul_le_mul_of_nonneg_left num (zero_le_one.trans kp)]
  have inside (s : ℝ) (c : Fin m) (dc : 0≤D c s) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      L c s+D c s*y∈Icc (L c s) (L c s+D c s):=
    ⟨le_add_of_nonneg_right (mul_nonneg dc hy.1),add_le_add (le_refl _) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 dc)⟩
  have cap (s : ℝ) (hs : s∈Icc a b) (x : ℝ) (hx : x∈Icc (L mother s) (L mother s+D mother s)) :
      |physicalKSHeightSlope φ hφ s x-u|≤k^3:=by
    have vel:=p.true_velocity hV (time hs) (physical s hs x hx)
    have tr:=abs_sub (physicalKSHeightSlope φ hφ s x-j.speed) (u-j.speed)
    rw [sub_sub_sub_cancel_right] at tr
    rw [cube]
    linarith only [vel,tr,drift]
  let Q : StoppedGridPair φ hφ L D mother a b base j.speed ℓ k i :=
    ⟨child,u,W,wp,by dsimp only [ℓ];linarith,move,age,fun s hs=>by
       have c : base+(i:ℝ)*ℓ+ℓ/2+(j.speed-u)*b+u*s=cen s:=by dsimp only [cen,G];ring
       simpa only [c] using chart s hs,
     fun s hs y hy=>by
       have childPos:=inside s child (width s hs).2 y hy
       have sub : Icc (L child s) (L child s+D child s)⊆Icc (L mother s) (L mother s+D mother s) := by
         rw [(chart s hs).2,(chart s hs).1]
         exact Icc_subset_Icc (le_max_left ..) (min_le_left ..)
       exact ⟨cap s hs _ (sub childPos),
         cap s hs _ (inside s mother (width s hs).1 y hy)⟩⟩
  exact ⟨Q,rfl,rfl,rfl⟩
end KS.Stability