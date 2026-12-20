import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
open Filter
open scoped Topology
namespace KS.Stability
/-- Strong convergence on one side suffices for the moving-cutoff product
against a uniformly bounded, weakly continuous opposite trajectory. -/
theorem strong_weak_pairing {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter I} {f g : I → H} {x y : H} (B : ℝ)
    (hf : Tendsto f l (𝓝 x)) (hg : ∀ q,Tendsto (fun i => inner ℝ q (g i)) l (𝓝 (inner ℝ q y)))
    (hb : ∀ᶠ i in l,‖g i‖≤B) : Tendsto (fun i => inner ℝ (f i) (g i)) l (𝓝 (inner ℝ x y)) := by
  have hn : Tendsto (fun i => ‖f i-x‖*B) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using (hf.sub (tendsto_const_nhds (x := x))).norm.mul_const B
  have hd : Tendsto (fun i => inner ℝ (f i-x) (g i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hn
    filter_upwards [hb] with i hi
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have D := hd.add (hg x)
  rw [zero_add] at D
  exact D.congr (fun i => by rw [inner_sub_left]; abel)
end KS.Stability