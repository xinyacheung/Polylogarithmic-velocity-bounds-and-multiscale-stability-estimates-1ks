import KS.Stability.JointWalls.TubeEstimate
import KS.Stability.JointWalls.Branch
import KS.Stability.JointWalls.TiltGeometry
import KS.Stability.JointWalls.CutGeometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
/-- With the child clipped by the physical tube at distance 3w, the branch,
test-derivative and shell-separation assumptions reduce to elementary
geometry and the physical coefficient cap. -/
theorem clipped_geometry (lc dc lm dm : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ))
    (o u w o₁ o₂ κ k B₁ B₂ h : ℝ) (hs : 0<P.start) (hw : 0<w) (hk : 1≤k) (hp : 0≤κ)
    (hb : 0≤B₁) (hc : 0≤B₂) (upper : o₁≤o+h) (lower : o-h≤o₂)
    (der : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (zero : ∀ i z,2 < |z| → ψ i z=0)
    (flat : ∀ x,|x|<1 → ψ 1 x=0 ∧ ψ 2 x=0)
    (d₁ : ∀ x,|ψ 1 x|≤B₁) (d₂ : ∀ x,|ψ 2 x|≤B₂)
    (width : ∀ r∈Icc 0 P.duration.val,0<dm (P.start+r) ∧ 0<dc (P.start+r))
    (charts : ∀ r∈Icc 0 P.duration.val,
      lc (P.start+r)=P.lc+P.vc*r ∧ dc (P.start+r)=P.dc+P.ec*r ∧
      lm (P.start+r)=P.lm+P.vm*r ∧ dm (P.start+r)=P.dm+P.em*r)
    (clip : ∀ r∈Icc 0 P.duration.val,
      lc (P.start+r)=max (lm (P.start+r)) (o+u*(P.start+r)-3*w) ∧
      lc (P.start+r)+dc (P.start+r)=min (lm (P.start+r)+dm (P.start+r)) (o+u*(P.start+r)+3*w))
    (speed : ∀ r∈Icc 0 P.duration.val,∀ z∈Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (P.start+r) (lc (P.start+r)+dc (P.start+r)*z)-u|≤k^3) :
    P.TubeGeometry lc dc lm dm ψ o u w o₁ o₂ κ k (B₁/w) (B₂/w^2) (κ*(w-h)) := by
  let T := P.duration
  let base := o+u*P.start
  have cap (r : ℝ) (hr : r∈Icc 0 T.val) := charts r hr
  have wl (r : ℝ) (hr : r∈Icc 0 T.val) : 0<P.dm+P.em*r ∧ 0<P.dc+P.ec*r := by
    simpa only [←(cap r hr).2.2.2,←(cap r hr).2.1] using width r hr
  have lbranch := @joint_wall_max_branch 0 T.val P.lm P.vm (base-3*w) u P.lc P.vc T.property (by
    intro r hr
    rw [←(cap r hr).1,(clip r hr).1,(cap r hr).2.2.1]
    congr 1; dsimp [base]; ring)
  have rbranch := @joint_wall_min_branch 0 T.val (P.lm+P.dm) (P.vm+P.em) (base+3*w) u (P.lc+P.dc) (P.vc+P.ec) T.property (by
    intro r hr
    have H := (clip r hr).2
    rw [(cap r hr).1,(cap r hr).2.1,(cap r hr).2.2.1,(cap r hr).2.2.2] at H
    convert H using 1 <;> try ring
    congr 1; dsimp [base]; ring)
  have jet (r : ℝ) (hr : r∈Icc 0 T.val) (z : ℝ) :=
    joint_wall_cut_geometry ψ P.lc P.dc P.vc P.ec base u w r z B₁ B₂ hw (wl r hr).2 d₁ d₂ flat
  refine ⟨hs,wl,?_,charts,der,zero,hw,?_,?_,hk,div_nonneg hb hw.le,div_nonneg hc (sq_nonneg _),
    fun r hr z _ => (jet r hr z).1,fun r hr z _ => (jet r hr z).2.1,?_,?_⟩
  · intro r hr x hx
    have H := clip r hr
    have G := cap r hr
    have l := (le_max_left ..).trans_eq H.1.symm
    have hh := H.2.trans_le (min_le_left ..)
    rw [G.1,G.2.2.1] at l
    rw [G.1,G.2.1,G.2.2.1,G.2.2.2] at hh
    exact ⟨lt_of_le_of_lt l hx.1,hx.2.trans hh⟩
  · rcases lbranch with l|l
    · exact Or.inl l
    · right; intro r hr; change P.lc+P.vc*r≤base+u*r-3*w; linarith only [l r hr]
  · rcases rbranch with hi|hi
    · left; intro r hr
      change P.lc+P.vc*r+(P.dc+P.ec*r)=P.lm+P.vm*r+(P.dm+P.em*r)
      linarith only [hi r hr]
    · right; intro r hr
      change base+u*r+3*w≤P.lc+P.vc*r+(P.dc+P.ec*r)
      linarith only [hi r hr]
  · intro r hr z _ active
    let x := P.lc+P.vc*r+(P.dc+P.ec*r)*z
    have C := (jet r hr z).2.2 active
    have time : base+u*r=o+u*(P.start+r) := by dsimp [base]; ring
    rw [time] at C
    have tilt := joint_wall_tilt_geometry T P.start P.lm P.dm P.vm P.em o₁ o₂ u κ r x hr (wl r hr).1
    have gap := joint_wall_shell_distance x o o₁ o₂ u (P.start+r) κ w h hp upper lower C
    exact gap.imp (fun g => g.trans_eq tilt.1.symm) (fun g => g.trans_eq tilt.2.symm)
  · intro r hr z hz
    change |physicalKSHeightSlope φ hφ (P.start+r) (P.lc+P.vc*r+(P.dc+P.ec*r)*z)-u|≤k^3
    simpa only [(cap r hr).1,(cap r hr).2.1] using speed r hr z hz
end JointWallLeaf
end KS.Stability
