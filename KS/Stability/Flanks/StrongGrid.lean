import KS.Stability.Flanks.StrongCellsSuffice
import KS.Stability.Flanks.ReceiverBadGrid
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)

def MacroStrongCutBound {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {amps : ℕ→ℝ} {n : ℕ} {d : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ amps n d α₀)
    (δ c ε t : ℝ) (rp : 0<(amps n)^(-1/3+δ)) (z : CellL2) : Prop :=
    let l:=w.L t
    let r:=l+w.D t
    let V:=amps n
    let j:=fun i=>(w.history i).layer
    let R:=V^(-1/3+δ)
    let I:=Finset.Icc (⌊l/R⌋-1) (⌊r/R⌋+1)
    let χ:=macroFlankLatticeHat R
    let q:=physicalTwoFlankWeight φ hφ R rp (V^(1-c)) (31/25) (5/4)
    let b:=fun x=> -(Real.log (q t x))/2
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv b x
    let mat:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    let Y:=fun x=>Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt (w.D t))⁻¹*jetRep z ((x-l)/(w.D t)))
    let η:=V^(4/3-α₀-2*κ₀)/512
    ∀ i∈I,(∃ x∈Icc l r,χ i x≠0 ∧ ¬receiverWeakFlankPoint φ hφ c δ V t x) →
      let X:=fun x=>χ i x*Y x
      macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -η*(∫ x,(X x)^2)

set_option maxHeartbeats 1000000 in
theorem macro_flank_strong_grid {δ ε : ℝ} (ep : 0<ε) (small : 4*ε≤1/4) (scale : α₀+2*κ₀<4*δ) (d : ℝ) (D1 : 1≤d)
    (budget : 4+(1/10000000000:ℝ)<d*((1/10000000000:ℝ)/2000)) :
    ∃ m : ℝ,1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ₀/2000)
    let V:=amps n
    1≤V₀ → m≤V → ∀ (w : JointWallPhysicalReceiverWindow φ hφ amps n d α₀)

    (G : JointWallPhysicalReceiverGrid w) (g : CellL2) (c : ℝ) (rp : 0<V^(-1/3+δ)) (i : Fin G.n),
    ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
    let s:=G.t i.castSucc
    let T:=G.T i
    let U:=G.U i
    let j:=fun k=>(w.history k).layer
    let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
    let W:=U.V (ancestorExp (-Bb) (G.suffix i.succ g))
    let t:=s+T.val-r
    (∀ x∈Ioo (w.L t) (w.L t+w.D t),(j (Fin.last n)).age*V^(2-κ₀)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    MacroStrongCutBound w δ c ε t rp (W.ageCurvature r) →
    let F:=macroFlankGridForms w G g _ rp (V^(1-c)) i r
    F.2≤ -(V^(4/3-α₀-2*κ₀)/512)*F.1 := by
  obtain ⟨m,hm,sl⟩:=macro_flank_strong_cells_suffice ep small scale d D1 budget
  refine ⟨m,hm,?_⟩
  intro φ hφ V₀ n A V h0 active w G g c rp i
  let j:=fun k=>(w.history k).layer
  let s:=G.t i.castSucc
  let T:=G.T i
  let U:=G.U i
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
  let W:=U.V (ancestorExp (-Bb) (G.suffix i.succ g))
  have jet:=W.toCurvaturePath.zero_trace_jet
  change ∀ᵐ r ∂volume.restrict (Ioc 0 T.val),_ at jet
  rw [←restrict_Ioo_eq_restrict_Ioc] at jet
  filter_upwards [jet,ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T.val))] with r jr hr
  let t:=s+T.val-r
  let l:=U.l+U.v*(T.val-r)
  let b:=U.d+U.e*(T.val-r)
  have age : T.val-r∈Icc (0:ℝ) T.val:=⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have clock : s+T.val=G.t i.succ:=G.clock i
  have inside : t∈Ioo w.a w.b:=by
    dsimp only [t]
    constructor <;> linarith only [(node i.castSucc).1,(node i.succ).2,clock,hr.2,hr.1]
  have within:=mem_Icc_of_Ioo inside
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
  intro _ _ _ _ _ _ _ deep strong
  have est:=sl V₀ n h0 active w t inside deep c rp jr strong
  dsimp only at est
  rw [L,D] at est
  let S:=fun x=>deriv (fun y=>∑ k,(j k).observe 0 0 y t) x+deriv (fun y=> -(Real.log (q t y))/2) x
  let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+(deriv (fun s=>q s x) t+physicalKSHeightSlope φ hφ t x*deriv (q t) x)/(2*q t x)
  let η:=V^(4/3-α₀-2*κ₀)/512
  change macroFlankForm S Q Y+ε*(∫ x,(deriv (deriv Y) x)^2)+η/2*E≤0 at est
  change 2*macroFlankForm S Q Y≤ -η*E
  have pos : 0≤ε*(∫ x,(deriv (deriv Y) x)^2):=mul_nonneg ep.le (integral_nonneg (fun _=>sq_nonneg _))
  linarith only [est,pos]
end KS.Stability
