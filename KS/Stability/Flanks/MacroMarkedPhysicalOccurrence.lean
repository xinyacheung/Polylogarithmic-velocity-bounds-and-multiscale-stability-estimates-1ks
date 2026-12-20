import KS.Stability.Flanks.MacroMarkedPhysicalFit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "δ₀" => (2/1000000:ℝ)

set_option maxHeartbeats 1500000 in
theorem macro_marked_physical_occurrence_uniform
    (Γ d : ℝ) (gp : 1≤Γ) (D1 : 1≤d) (budget : 4+κ₀<d*(κ₀/2000)) :
    ∃ B : ℝ,1≤B ∧ ∀ {ε : ℝ},0<ε → 4*ε≤1/4 → ∃ floor : ℝ,1<floor ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ₀/2000)
    let V:=A n
    let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    1≤V₀ → floor≤V →
    (∀ w : JointWallPhysicalReceiverWindow φ hφ A n d α₀,w.b-w.a=T →
      (∃ o : ℝ,∀ s∈Icc w.a w.b,∀ x∈Icc (w.L s) (w.L s+w.D s),
        |x-(o+(w.history (Fin.last n)).layer.speed*s)|≤3*W) →
      (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
        j.age*V^(2-κ₀)/2≤j.bareObservation 0 0 s x) →
      MacroMarkedPhysicalFit w Γ B ε) →
    MacroPhysicalFlankOccurrence (φ:=φ) (hφ:=hφ) A n d α₀ κ₀ T W := by
  obtain ⟨B,m,bp,hm,pay⟩:=macro_flank_paid_from_good (κ:=κ₀) (α:=α₀) (δ:=δ₀)
    (by norm_num) (by norm_num) D1 budget (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B,bp,?_⟩
  intro ε ep small
  obtain ⟨k,_,grid⟩:=macro_flank_strong_grid (δ:=δ₀) ep small (by norm_num) d D1 budget
  obtain ⟨u,geom⟩:=macro_flank_weak_or_one_marker (cW:=c₀) (δW:=δ₀)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Γ (2048*(2*B)) (4*c₀)
    gp (by linarith only [bp]) (by norm_num)
  refine ⟨max m (max k u),hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n A V T W h0 high fit w dur strip deep G
  have mv : m≤V:=(le_max_left ..).trans high
  have kv : k≤V:=(le_max_left ..).trans ((le_max_right ..).trans high)
  have uv : u≤V:=(le_max_right ..).trans ((le_max_right ..).trans high)
  have vp:=zero_lt_one.trans (hm.trans_le mv)
  have tp : 0≤w.b-w.a:=by rw [dur];dsimp only [T];positivity
  have rp:=Real.rpow_pos_of_pos vp (-1/3+δ₀)
  obtain ⟨o,os⟩:=strip
  obtain ⟨m',Y,enc,mp,ml,mh,vel,em,fee,hot⟩:=geom D1 uv w dur o os
  have licensed:=fit w dur ⟨o,os⟩ deep
  obtain ⟨shape,sm,scost,fitted⟩:=licensed m' Y mp ml mh vel
  apply pay V₀ n h0 mv w G c₀ (by norm_num) rp
  intro g
  refine ⟨enc∪shape,em.union sm,?_,?_⟩
  · apply macro_flank_two_clocks vp (zero_le_one.trans bp) tp enc shape _ scost
    rwa [dur]
  intro i
  let s:=G.t i.castSucc
  let T':=G.T i
  let U:=G.U i
  let j:=fun v=>(w.history v).layer
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T'.val)) (U.l+U.v*T'.val) (U.d+U.e*T'.val)
  let W':=U.V (ancestorExp (-Bb) (G.suffix i.succ g))
  have jet:=W'.toCurvaturePath.zero_trace_jet
  change ∀ᵐ r ∂volume.restrict (Ioc 0 T'.val),_ at jet
  rw [←restrict_Ioo_eq_restrict_Ioc] at jet
  filter_upwards [jet,grid V₀ n h0 kv w G g c₀ rp i,ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=T'.val))] with r jr gr hr
  intro outside
  let t:=s+T'.val-r
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have clock : s+T'.val=G.t i.succ:=G.clock i
  have inside : t∈Ioo w.a w.b:=by
    dsimp only [t];constructor <;> linarith only [(node i.castSucc).1,(node i.succ).2,clock,hr.2,hr.1]
  have noG : t∉enc:=fun h=>outside (Or.inl h)
  have noS : t∉shape:=fun h=>outside (Or.inr h)
  apply gr (deep t inside)
  dsimp only [MacroStrongCutBound]
  intro v hv exc
  obtain weak|mark:=hot t (mem_Icc_of_Ioo inside) noG v
  · obtain ⟨x,hx,hχ,notWeak⟩:=exc
    exact False.elim (notWeak (weak x hx hχ))
  · exact fitted t inside noS rp jr v hv exc mark
theorem macro_marked_physical_occurrence {ε : ℝ} (ep : 0<ε) (small : 4*ε≤1/4)
    (Γ d : ℝ) (gp : 1≤Γ) (D1 : 1≤d) (budget : 4+κ₀<d*(κ₀/2000)) :
    ∃ B floor : ℝ,1≤B ∧ 1<floor ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ₀/2000)
    let V:=A n
    let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    1≤V₀ → floor≤V →
    (∀ w : JointWallPhysicalReceiverWindow φ hφ A n d α₀,w.b-w.a=T →
      (∃ o : ℝ,∀ s∈Icc w.a w.b,∀ x∈Icc (w.L s) (w.L s+w.D s),
        |x-(o+(w.history (Fin.last n)).layer.speed*s)|≤3*W) →
      (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
        j.age*V^(2-κ₀)/2≤j.bareObservation 0 0 s x) →
      MacroMarkedPhysicalFit w Γ B ε) →
    MacroPhysicalFlankOccurrence (φ:=φ) (hφ:=hφ) A n d α₀ κ₀ T W := by
  obtain ⟨B,bp,all⟩:=macro_marked_physical_occurrence_uniform Γ d gp D1 budget
  obtain ⟨floor,hf,H⟩:=all ep small
  exact ⟨B,floor,bp,hf,H⟩

end KS.Stability
