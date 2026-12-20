import KS.Stability.Flanks.ReceiverBadGrid
import KS.Stability.Flanks.LocalContraction
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_paid_from_good {κ d α δ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) (hd : 0<δ) (hs : δ≤1/3) :
    ∃ B m : ℝ,1≤B ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    1≤V₀ → m≤V → ∀ (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    (G : JointWallPhysicalReceiverGrid w) (c : ℝ),0≤c → ∀ rp : 0<V^(-1/3+δ),
    let η:=V^(4/3-α-2*κ)/512
    (∀ g : CellL2,∃ bad : Set ℝ,MeasurableSet bad ∧
      B*V^(4/3+4*c)*((volume.restrict (Ioc w.a w.b)).real bad)≤η/2*(w.b-w.a) ∧
      ∀ i,∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),G.t i.castSucc+(G.T i).val-r∉bad →
        let F:=macroFlankGridForms w G g _ rp (V^(1-c)) i r
        F.2≤ -η*F.1) → FlankRatesPaid w G η := by
  obtain ⟨B,m,bp,hm,rough⟩:=macro_flank_receiver_bad_grid hk hk₁ D1 budget ha hd hs
  refine ⟨B+1,m,by linarith only [bp],hm,?_⟩
  intro φ hφ V₀ n A V h0 active w G c hc rp η good
  have V1:=hm.le.trans active
  have vp:=zero_lt_one.trans_le V1
  let scale:=V^(4/3+4*c)
  have ep : η≤scale:=by
    have H:=Real.rpow_le_rpow_of_exponent_le V1 (show 4/3-α-2*κ≤4/3+4*c by linarith only [ha,hk,hc])
    have P:=Real.rpow_nonneg vp.le (4/3-α-2*κ)
    dsimp only [η,scale]
    linarith only [H,P]
  refine ⟨_,rp,_,Real.rpow_pos_of_pos vp (1-c),?_⟩
  intro g
  obtain ⟨bad,bm,fee,net⟩:=good g
  refine ⟨bad,(B+1)*scale,bm,by dsimp only [scale];positivity,fee,?_⟩
  intro i
  filter_upwards [net i,rough V₀ n h0 active w G g c hc rp i] with r light pair
  let F:=macroFlankGridForms w G g _ rp (V^(1-c)) i r
  let s:=G.t i.castSucc+(G.T i).val-r
  change F.2≤(bad.indicator (fun _ : ℝ=>(B+1)*scale) s-η)*F.1
  by_cases h : s∈bad
  · rw [indicator_of_mem h]
    exact pair.2.trans (mul_le_mul_of_nonneg_right (by change B*scale≤(B+1)*scale-η;linarith only [ep]) pair.1)
  · rw [indicator_of_notMem h,zero_sub]
    exact light h
end KS.Stability
