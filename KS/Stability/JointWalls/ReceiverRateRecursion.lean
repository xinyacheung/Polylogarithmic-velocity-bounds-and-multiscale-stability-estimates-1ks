import KS.Stability.JointWalls.ParentFragmentRate
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform complete-window induction at one physical amplitude. -/
def JointWallReceiverRate {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V : ℕ → ℝ) (i : ℕ) (d α H rate : ℝ) : Prop :=
  ∀ w : JointWallPhysicalReceiverWindow φ hφ V i d α,w.b-w.a=H →
    ∀ G : JointWallPhysicalReceiverGrid w,‖G.flow‖≤Real.exp (rate*(w.b-w.a))

/-- Sum the actual receiver recurrence backward from its finite terminal
amplitude. The scalar price and its summation do not depend on either
the number of shallow receivers or their number of time steps. -/
theorem joint_wall_receiver_rate_recursion {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V : ℕ → ℝ) (N : ℕ) (m g d κ α ct P K rough base : ℝ)
    (vp : ∀ i,0<V i) (hm : 1<m) (hg : 0<g ∧ g<1)
    (hk : 0≤κ) (ha : 0≤α) (tp : 0<ct) (pp : 0≤P) (kp : 0≤K) (rp : 0≤rough)
    (budget : 4+κ<d*g) (active : ∀ i<N,m≤V i) (next : ∀ i<N,V (i+1)=(V i)^(1-g)) :
    let H:=fun i=>ct*(V i)^(d-κ)
    let fee:=fun i=>Real.log (9+432*P*K)+(V (i+1))^(d+4/3-α)/4+rough*(V i)^(4/3:ℝ)*H (i+1)
    let C:=max (Real.log (9+432*P*K)/ct) (max (1/(4*ct)) rough)
    let ε:=min (d-κ) (min (g*d-κ-(1-g)*(4/3-α)) (g*(d-κ)-4/3))
    JointWallReceiverRate (φ:=φ) (hφ:=hφ) V N d α (H N) base →
    (∀ i<N,∀ r,base≤r → JointWallReceiverRate (φ:=φ) (hφ:=hφ) V (i+1) d α (H (i+1)) r →
      ∀ w : JointWallPhysicalReceiverWindow φ hφ V i d α,w.b-w.a=H i →
        ∀ G : JointWallPhysicalReceiverGrid w,‖G.flow‖≤Real.exp (r*H i+fee i)) →
    JointWallReceiverRate (φ:=φ) (hφ:=hφ) V 0 d α (H 0) (base+(3*C)*m^(-ε)/(1-m^(-ε*g))) := by
  intro H fee C ε terminal step
  have hp (i : ℕ) : 0<H i:=mul_pos tp (Real.rpow_pos_of_pos (vp i) _)
  have fpos (i : ℕ) : 0≤fee i:=by
    have kl : 0≤Real.log (9+432*P*K):=Real.log_nonneg (by nlinarith only [mul_nonneg pp kp])
    have vi:=(vp i).le
    have vn:=(vp (i+1)).le
    have hn:=(hp (i+1)).le
    dsimp only [fee];positivity
  let inc:=fun i=>fee i/H i
  let Q:=fun i=>base+∑ j∈Finset.Ico i N,inc j
  have above (i) : base≤Q i:=le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>div_nonneg (fpos j) (hp j).le))
  have endrate : Q N=base:=by simp [Q]
  have loss (i : ℕ) (hi : i<N) : Q i*H i=Q (i+1)*H i+fee i:=by
    have split : Q i=Q (i+1)+inc i:=by
      dsimp only [Q]
      rw [Finset.sum_eq_sum_Ico_succ_bot hi inc]
      ring
    rw [split,add_mul,show inc i*H i=fee i from div_mul_cancel₀ _ (hp i).ne']
  have run (k : ℕ) : ∀ i,k+i=N → JointWallReceiverRate (φ:=φ) (hφ:=hφ) V i d α (H i) (Q i):=by
    induction k with
    | zero =>
      intro i eqn
      have eqi : i=N:=by omega
      subst i;rw [endrate];exact terminal
    | succ k ih =>
      intro i eqn w dur G
      have use:=step i (by omega) (Q (i+1)) (above _) (ih (i+1) (by omega)) w dur G
      rw [dur,loss i (by omega)];exact use
  have Qprice:=joint_wall_parent_fragment_rate_chain N V Q m g d κ α ct P K rough hm hg hk ha tp pp kp rp
    budget active next (fun i hi=>by have eqn:=loss i hi;dsimp only [H,fee] at eqn ⊢;linarith only [eqn])
  rw [endrate] at Qprice
  intro w dur G
  have paid:=run N 0 (Nat.add_zero _) w dur G
  exact paid.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Qprice (sub_nonneg.mpr w.ordered)))
end KS.Stability