import KS.Stability.Flanks.GateWindowSupply
import KS.Stability.Flanks.JumpLiveVariance
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

noncomputable def macroFlankKernelCap : ℝ := SchwartzMap.seminorm ℝ 0 0 unitFlankKernel

theorem macroFlankKernelCap_nonneg : 0≤macroFlankKernelCap :=
  apply_nonneg (SchwartzMap.seminorm ℝ 0 0) _

noncomputable def macroFlankGateWing {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y m:ℝ→ℝ) (s V h rad sign:ℝ) : ℝ→ℝ := fun t=>
  ∫ x in (j.u+9*h*V)..(j.v-9*h*V),deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    (sign*(x-Y (t-s)))*(physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-m t)^2

noncomputable def macroFlankGateMajorant {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y mL mR:ℝ→ℝ) (s V h rad B:ℝ) : ℝ→ℝ := fun t=>
  B*(h*V)*V^2+(2+12*macroFlankKernelCap)*(macroFlankGateWing j Y mL s V h rad (-1) t+
    macroFlankGateWing j Y mR s V h rad 1 t)

theorem macro_flank_gate_wing_of_platform {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {j:PhysicalFiniteHeightLayer φ hφ} {Y m:ℝ→ℝ} {s l u V h rad sign:ℝ}
    (lu:l≤u) (reg:MacroFlankPlatformRegular j Y m s l u V h rad sign) :
    let Q:=macroFlankGateWing j Y m s V h rad sign
    IntervalIntegrable Q volume (s+l) (s+u) ∧
    (∫ τ in (s+l)..(s+u),Q τ)=macroFlankVarianceIntegral j Y m s l u V h rad sign := by
  intro Q
  have ab:s+l≤s+u:=by linarith
  let G:=fun τ:ℝ=>∫ x in (j.u+9*h*V)..(j.v-9*h*V),
    deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (sign*(x-Y ((projIcc (s+l) (s+u) ab τ)-s)))*
    (physicalKSGalileanVelocity φ hφ j.speed j.epoch τ x-m τ)^2
  have eq:EqOn G Q (uIcc (s+l) (s+u)):=by
    rw [uIcc_of_le ab];intro τ hτ
    simp only [G,Q,macroFlankGateWing,projIcc_of_mem ab hτ]
  refine ⟨(reg.2 ab).congr (fun _ ht=>eq (uIoc_subset_uIcc ht)),?_⟩
  rw [macroFlankVarianceIntegral,dite_eq_left ab]
  exact intervalIntegral.integral_congr eq.symm

def MacroFlankGateComparison {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Φ Y mL mR:ℝ→ℝ) (s l u V h T rad B H:ℝ) : Prop :=
  let J:=macroFlankGateMajorant j Y mL mR s V h rad B
  IntervalIntegrable J volume (s+l) (s+u) ∧ (∀ t∈Icc (s+l) (s+u),0≤J t) ∧
  (∫ t in (s+l)..(s+u),J t)≤T*B*(h*V)*V^2+(2+12*macroFlankKernelCap)*(2*(H*T*rad*V^(2-2/24000:ℝ))) ∧
  ∀ rp:0<rad,∀ t∈Icc (s+l) (s+u),let lab:=Y (t-s)+j.speed*(t-j.epoch)
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t lab
    let m:=physicalTwoFlankCenter φ hφ rad rp t lab
    ∀ k:ℝ,0<k → A=k^3 → ∀ e f:ℝ,e≤f →
    (∫ x in e..f,(macroFlankShapeCutoff rad lab x)^2*
      (physicalKSHeightSlope φ hφ t x-(m+k^3*Φ (k*(x-lab))))^2/2)≤J t

theorem macro_flank_gate_short_window (Φ:ℝ→ℝ) {Z:ℝ} (zp:0≤Z) (cf:Continuous Φ)
    (wave:∀ y,|Φ y|≤Z) (dint:Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    ∃ B:ℝ,1≤B ∧ ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {j k:PhysicalFiniteHeightLayer φ hφ} {s t l u h V T rad L R E K H:ℝ}
    (Y mL mR:ℝ→ℝ),MacroFlankShortSource j k s t h V E K → s+2*T=t →
    0<h → 1≤V → 0<T → 1≤h*V → 40*h*V≤rad → T≤l → l≤u → u≤2*T →
    (∀ q∈Icc l u,(j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R)) →
    (∀ side:Bool,let m:=if side then mR else mL
      let sign:ℝ:=if side then 1 else -1
      MacroFlankPlatformRegular j Y m s l u V h rad sign ∧
      macroFlankVarianceIntegral j Y m s l u V h rad sign≤H*T*rad*V^(2-2/24000:ℝ)) →
    MacroFlankGateComparison j Φ Y mL mR s l u V h T rad B H := by
  obtain ⟨B,hB,gate⟩:=macro_flank_gate_window_supply Φ zp cf wave dint
  refine ⟨B,hB,?_⟩
  intro φ hφ j k s t l u h V T rad L R E K H Y mL mR src time hp V1 tp hV wide start lu stop walls wings
  let a:=s+l;let b:=s+u;let c:=j.u+9*h*V;let d:=j.v-9*h*V
  let z:=fun τ=>Y (τ-s)
  have vp:=zero_lt_one.trans_le V1
  have rp:0<rad:=by linarith only [mul_pos hp vp,wide]
  have ab:a≤b:=by dsimp only [a,b];linarith
  have ap:0<a:=by have hs:=src.positive;rw [src.first] at hs;dsimp only [a];linarith
  have len:b-a≤T:=by dsimp only [a,b];linarith
  have room (τ:ℝ) (hτ:τ∈Icc a b):Icc (z τ-3*rad) (z τ+3*rad)⊆Icc c d:=by
    let q:=τ-s
    have qwin:q∈Icc l u:=⟨by dsimp only [q,a] at *;linarith [hτ.1],by dsimp only [q,b] at *;linarith [hτ.2]⟩
    obtain ⟨⟨ll,rr⟩,⟨yl,yr⟩⟩:=walls q qwin
    have qV:=mul_nonneg (tp.le.trans (start.trans qwin.1)) vp.le
    intro x hx
    change Y q-3*rad≤x ∧ x≤Y q+3*rad at hx
    constructor <;> dsimp only [c,d] <;> nlinarith only [ll,rr,yl,yr,hx.1,hx.2,qV,wide,mul_pos hp vp]
  have cd:c≤d:=by
    have ha:=room a ⟨le_rfl,ab⟩ (show z a∈Icc (z a-3*rad) (z a+3*rad) by constructor <;> linarith)
    exact ha.1.trans ha.2
  have cap (τ:ℝ) (hτ:τ∈Icc a b) (x:ℝ) (hx:x∈Icc c d):
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch τ x|≤V:=by
    have hh:=src.cap τ (show τ∈Icc k.a k.b by
      rw [src.first,src.last];change s+l≤τ ∧ τ≤s+u at hτ;constructor <;> linarith [hτ.1,hτ.2]) x
      (show x∈Icc k.u k.v by rw [src.lower,src.upper];change j.u+9*h*V≤x ∧ x≤j.v-9*h*V at hx;constructor <;> nlinarith only [hx.1,hx.2,mul_pos hp vp])
    simpa only [src.speed,src.epoch] using hh
  have kernel (y:ℝ):|(unitFlankKernel y).re|≤macroFlankKernelCap:=
    (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ unitFlankKernel y)
  obtain ⟨iL,bL⟩:=macro_flank_gate_wing_of_platform lu (wings false).1
  obtain ⟨iR,bR⟩:=macro_flank_gate_wing_of_platform lu (wings true).1
  let v:=physicalKSGalileanVelocity φ hφ j.speed j.epoch
  let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
  let QL:=fun τ=>∫ x in c..d,η (-(x-z τ))*(v τ x-mL τ)^2
  let QR:=fun τ=>∫ x in c..d,η (x-z τ)*(v τ x-mR τ)^2
  have leftID:macroFlankGateWing j Y mL s V h rad (-1)=QL:=by
    funext τ;simp only [macroFlankGateWing,neg_one_mul,QL,c,d,z,v,η]
  have rightID:macroFlankGateWing j Y mR s V h rad 1=QR:=by
    funext τ;simp only [macroFlankGateWing,one_mul,QR,c,d,z,v,η]
  have jid:macroFlankGateMajorant j Y mL mR s V h rad B=
      fun τ=>B*(h*V)*V^2+(2+12*macroFlankKernelCap)*(QL τ+QR τ):=by
    funext τ;change _+_*(macroFlankGateWing _ _ _ _ _ _ _ _ _+macroFlankGateWing _ _ _ _ _ _ _ _ _)=_
    rw [leftID,rightID]
  have run (e f:ℝ) (ef:e≤f):=gate (φ:=φ) (hφ:=hφ) ab ap len rp hp V1 hV wide macroFlankKernelCap_nonneg kernel
    j.speed j.epoch c d e f cd ef z mL mR room cap
    (by simpa only [Bool.false_eq_true,ite_false,ite_true,leftID] using iL)
    (by simpa only [Bool.false_eq_true,ite_false,ite_true,rightID] using iR)
    (by simpa only [Bool.false_eq_true,ite_false,ite_true,macroFlankGateWing,neg_one_mul] using bL.trans_le (wings false).2)
    (by simpa only [Bool.false_eq_true,ite_false,ite_true,macroFlankGateWing,one_mul] using bR.trans_le (wings true).2)
  have base:=run 0 0 le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [jid] using base.1
  · simpa only [jid] using base.2.1
  · simpa only [jid] using base.2.2.1
  · intro _ τ hτ lab A m K Kp eq e f ef
    simpa only [jid] using (run e f ef).2.2.2 τ hτ K Kp eq

end KS.Stability
