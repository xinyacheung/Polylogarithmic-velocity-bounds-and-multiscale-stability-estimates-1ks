import KS.Stability.JointWalls.StoppedRateSum
import KS.Stability.JointWalls.WeightedShellPrice
open Set Filter MeasureTheory
namespace KS.Stability
/-- Uniform for an actual conjugated shell prefactor P. The rectangular
near-cell count is paid inside each logarithm before stopping-chain summation. -/
theorem joint_wall_weighted_stopped_rate (n : ℕ) (V k W : ℕ → ℝ)
    (m g ε ct P K : ℝ) (hm : 1<m) (hg : 0<g ∧ g<1)
    (hε : 0<ε) (ctpos : 0<ct) (hP : 0≤P) (hK : 0≤K)
    (active : ∀ i<n,m≤V i) (next : ∀ i<n,V (i+1)=(V i)^(1-g))
    (hk : ∀ i<n,0≤k i) (hw : ∀ i<n,0≤W i) :
    let fee := fun i => 144*P*K*Real.exp (-(k i*W i)/16)
    (∑ i∈Finset.range n,Real.log (9+3*fee i)/(ct*(V i)^ε))≤
      (Real.log (9+432*P*K)/ct)*m^(-ε)/(1-m^(-ε*g)) := by
  intro fee
  have H := joint_wall_stopped_rate_sum n V k W m g ε ct (P*K/78) hm hg hε ctpos
    (div_nonneg (mul_nonneg hP hK) (by norm_num)) active next hk hw
  dsimp only at H
  rw [show 11232*(P*K/78)=144*P*K by ring,show 33696*(P*K/78)=432*P*K by ring] at H
  exact H
end KS.Stability