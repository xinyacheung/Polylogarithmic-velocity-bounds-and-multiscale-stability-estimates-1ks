import KS.Stability.ShockProfiles.ShootingDomain
import Mathlib.Topology.MetricSpace.Contracting
open scoped NNReal
open Set Metric
namespace KS.Stability
/-- Uniform two-coordinate contraction on the shooting rectangle. Each
coordinate change is priced in the product supremum metric. -/
theorem shot_fixed_point (F : ℝ×ℝ → ℝ×ℝ) (c : ℝ×ℝ) {R : ℝ} (rp : 0≤R)
    (center : dist (F c) c≤R/2)
    (first : ∀ p∈closedBall c R,∀ q∈closedBall c R,p.2=q.2 →
      dist (F p) (F q)≤(1/4)*dist p.1 q.1)
    (second : ∀ p∈closedBall c R,∀ q∈closedBall c R,p.1=q.1 →
      dist (F p) (F q)≤(1/4)*dist p.2 q.2) :
    ∃ p∈closedBall c R,F p=p := by
  let S := closedBall c R
  have hc : c∈S := mem_closedBall_self rp
  have L (p : ℝ×ℝ) (hp : p∈S) (q : ℝ×ℝ) (hq : q∈S) : dist (F p) (F q)≤(1/2)*dist p q := by
    let m : ℝ×ℝ := (q.1,p.2)
    have hm : m∈S := by
      change max (dist q.1 c.1) (dist p.2 c.2)≤R
      exact max_le ((le_max_left ..).trans hq) ((le_max_right ..).trans hp)
    have a := first p hp m hm rfl
    have b := second m hm q hq rfl
    have h := (dist_triangle (F p) (F m) (F q)).trans (add_le_add a b)
    have d1 : dist p.1 q.1≤dist p q := le_max_left .. 
    have d2 : dist p.2 q.2≤dist p q := le_max_right ..
    change dist (F p) (F q)≤1/4*dist p.1 q.1+1/4*dist p.2 q.2 at h
    linarith
  have maps : MapsTo F S S := by
    intro x hx
    have D := (dist_triangle (F x) (F c) c).trans (add_le_add (L x hx c hc) center)
    change dist x c≤R at hx
    change dist (F x) c≤R
    linarith
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have short : ContractingWith k (maps.restrict F S S) :=
    ⟨by change (1/2:ℝ)<1;norm_num,LipschitzWith.of_dist_le_mul fun x y => L x x.property y y.property⟩
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps short hc (edist_ne_top c (F c))
  exact ⟨x,hx,hf⟩

end KS.Stability