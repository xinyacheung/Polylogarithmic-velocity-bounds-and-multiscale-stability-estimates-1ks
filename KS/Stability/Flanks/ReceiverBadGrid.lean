import KS.Stability.Flanks.ReceiverBadSlice
import KS.Stability.Flanks.PhysicalGridRate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_receiver_bad_grid {κ d α δ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) (hd : 0<δ) (hs : δ≤1/3) :
    ∃ B m : ℝ,0≤B ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    1≤V₀ → m≤V → ∀ (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    (G : JointWallPhysicalReceiverGrid w) (g : CellL2) (c : ℝ),0≤c →
    ∀ (rp : 0<V^(-1/3+δ)) (i : Fin G.n),∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
      let F:=macroFlankGridForms w G g _ rp (V^(1-c)) i r
      0≤F.1 ∧ F.2≤B*V^(4/3+4*c)*F.1 := by
  obtain ⟨B,m,bp,hm,sl⟩:=macro_flank_receiver_bad_slice hk hk₁ D1 budget ha hd hs
  refine ⟨2*B,m,by positivity,hm,?_⟩
  intro φ hφ V₀ n A V h0 active w G g c hc rp i
  let j:=fun k=>(w.history k).layer
  let s:=G.t i.castSucc
  let T:=G.T i
  let U:=G.U i
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
  let W:=U.V (ancestorExp (-Bb) (G.suffix i.succ g))
  have jet:=W.toCurvaturePath.zero_trace_jet
  rw [restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [jet,ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T.val))] with r jr hr
  let t:=s+T.val-r
  let l:=U.l+U.v*(T.val-r)
  let b:=U.d+U.e*(T.val-r)
  have age : T.val-r∈Icc (0:ℝ) T.val:=⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1.le⟩
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have clock : s+T.val=G.t i.succ:=G.clock i
  have within : t∈Icc w.a w.b:=by
    dsimp only [t]
    constructor <;> linarith only [(node i.castSucc).1,(node i.succ).2,clock,age.1,hr.1]
  have te : s+(T.val-r)=t:=by dsimp only [t];ring
  obtain ⟨L,D⟩:=G.charts i (T.val-r) age
  change w.L (s+(T.val-r))=l at L
  change w.D (s+(T.val-r))=b at D
  rw [te] at L D
  have wide : 0<b:=D ▸ w.wide t within
  let u:=W.agePath (projIcc 0 T.val T.property r)
  let z:=W.ageCurvature r
  let q:=physicalTwoFlankWeight φ hφ _ rp (V^(1-c)) (31/25) (5/4)
  let Y:=fun x=>Real.exp ((∑ k,(j k).observe 0 0 x t)+(-(Real.log (q t x))/2))*((Real.sqrt b)⁻¹*jetRep z ((x-l)/b))
  let E:=roughCellPair (fun y=>Real.exp (2*∑ k,(j k).observe 0 0 (l+b*y) t)/q t (l+b*y)) u u
  have est:=sl V₀ n h0 active w.history t l b c (w.start.trans_le within.1) wide hc (fun k=>w.time k within)
    (fun k x hx=>w.space k t within x (by rwa [L,D])) rp jr
  let F:=macroFlankGridForms w G g _ rp (V^(1-c)) i r
  have eqE : F.1=E:=rfl
  have ep : 0≤E:=by
    apply integral_nonneg
    intro y
    have H:=physicalTwoFlankWeight_bounds φ hφ _ rp (V^(1-c)) (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) t (l+b*y)
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (H.1.trans_le H.2.1).le) (mul_self_nonneg _)
  have bend : 0≤∫ x,(deriv (deriv Y) x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  change 0≤F.1 ∧ F.2≤2*B*V^(4/3+4*c)*F.1
  refine ⟨eqE ▸ ep,?_⟩
  change _≤B*V^(4/3+4*c)*E-(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2) at est
  have twice {x y b v e : ℝ} (h : x≤b*v*e-(5/16:ℝ)*y) (y0 : 0≤y) : 2*x≤2*b*v*e:=by linarith only [h,y0]
  exact twice est bend

end KS.Stability
