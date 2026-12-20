import KS.Stability.Estimates.SignedMacroReceiverLocalization
import KS.Stability.Flanks.LocalContraction
import KS.Stability.Estimates.SignedMacroScaleBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Only one local drift tube is tested at a time; the test uses physical
time, physical curvature, and the same terminal datum throughout. -/
def MacroPhysicalFlankOccurrence {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (A : ℕ→ℝ) (n : ℕ) (d α κ T W : ℝ) : Prop :=
  ∀ c : JointWallPhysicalReceiverWindow φ hφ A n d α,c.b-c.a=T →
    (∃ o : ℝ,∀ s∈Icc c.a c.b,∀ x∈Icc (c.L s) (c.L s+c.D s),
      |x-(o+(c.history (Fin.last n)).layer.speed*s)|≤3*W) →
    (∀ s∈Ioo c.a c.b,∀ x∈Ioo (c.L s) (c.L s+c.D s),let j:=(c.history (Fin.last n)).layer
      j.age*(A n)^(2-κ)/2≤j.bareObservation 0 0 s x) →
    ∀ G : JointWallPhysicalReceiverGrid c,
      FlankRatesPaid c G ((A n)^(4/3-α-2*κ)/512)

theorem macro_physical_flank_local_to_full (d : ℝ) (D1 : 1≤d)
    (budget : 4+(1/10000000000:ℝ)<d*((1/10000000000:ℝ)/2000)) :
    let κ : ℝ:=1/10000000000
    let α : ℝ:=3/10000000000
    ∃ Γ m : ℝ,1≤Γ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
    1≤V₀ → m≤V → MacroPhysicalFlankOccurrence (φ:=φ) (hφ:=hφ) A n d α κ T (4096*Γ*(V*T)) →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A n d α κ T 0 := by
  intro κ α
  have kp : 0<κ:=by norm_num [κ]
  have k1 : κ≤1:=by norm_num [κ]
  have ap : 0<α:=by norm_num [α]
  have hs : 2*κ<α:=by norm_num [κ,α]
  have he : 0<4/3-α-2*κ:=by norm_num [κ,α]
  obtain ⟨γ,m₀,K,_,hm,kp₀,schur⟩:=signed_macro_receiver_localization kp k1 D1 budget ap hs he
  let Γ:=max 1 γ
  have gp : 1≤Γ:=le_max_left .. 
  obtain ⟨vmin,scales⟩:=Filter.eventually_atTop.1 (signed_macro_scale_budget Γ (144*192*K) gp (by positivity))
  refine ⟨Γ,max m₀ vmin,gp,hm.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n A V T V1 high occurrence w dur deep G
  have m0: m₀≤V := (le_max_left ..).trans high
  have vs: vmin≤V := (le_max_right ..).trans high
  have vp:=zero_lt_one.trans (hm.trans_le m0)
  let k:=(2*V)^(1/3:ℝ)
  let W:=4096*Γ*(V*T)
  let ℓ:=W/4
  let η:=V^(4/3-α-2*κ)/512
  let gain:=η/8*T
  have kpos : 1≤k:=Real.one_le_rpow (by linarith only [hm,m0] : 1≤2*V) (by norm_num)
  have cube : k^3=2*V:=by
    dsimp only [k]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)];norm_num
  obtain ⟨floor,ell,gn,logfee,gap,age,sep,paid⟩:=scales V vs k kpos cube
  have use:=schur V₀ n w G 0 ℓ k W 192 Γ gain V1 m0 kpos cube (le_max_right ..) le_rfl gn ell floor
    (by dsimp only [ℓ];linarith) (dur ▸ age) (dur ▸ sep) (dur ▸ gap)
  have bound:=use (by
    intro c history ca cb o inside J
    have dT : c.b-c.a=T := by rw [ca,cb,dur]
    have room : ∀ s∈Ioo c.a c.b,∀ x∈Ioo (c.L s) (c.L s+c.D s),let j:=(c.history (Fin.last n)).layer
        j.age*V^(2-κ)/2≤j.bareObservation 0 0 s x := by
      intro s hs x hx
      have sub:=inside s x ⟨hx.1.le,hx.2.le⟩
      have actual : x∈Ioo (w.L s) (w.L s+w.D s) := by
        have l:= (inside s (c.L s) ⟨le_rfl,by linarith only [hx.1,hx.2]⟩).1.1
        have r:= (inside s (c.L s+c.D s) ⟨by linarith only [hx.1,hx.2],le_rfl⟩).1.2
        exact ⟨l.trans_lt hx.1,hx.2.trans_le r⟩
      rw [history]
      exact deep s (by simpa only [ca,cb] using hs) x actual
    have loc:=occurrence c dT ⟨o,fun s _ x hx=>by simpa only [history] using (inside s x hx).2⟩ room J
    have amp (i : Fin (n+1)) : 1≤A i.val:=Real.one_le_rpow V1 (pow_nonneg (by linarith only [k1]) _)
    have use:=macro_flank_local_contraction kp k1 D1 budget c J amp η (by simpa only [dT] using logfee) loc
    simpa only [dT,gain,η] using use)
  rw [zero_mul,Real.exp_zero]
  exact (bound.trans paid).trans (Real.exp_le_one_iff.mpr (by linarith only [gn]))

end KS.Stability
