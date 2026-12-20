import KS.Stability.SeparatedScales.ReceiverLiveHit
import KS.Stability.Flanks.JumpChartSelection
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "δ₀" => (2/1000000:ℝ)

/-- The paid original cover: the measured phase and budget are taken on the
same lives used to recover every isolated eligible original coarse label. -/
def SeparatedFundedLives {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {amps : ℕ→ℝ} {n : ℕ} {d : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ amps n d α₀)
    (Φ:ℝ→ℝ) (Γ C₀ o : ℝ) : Prop :=
    let V:=amps n
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let _W:=4096*Γ*(V*T)
    let S:=2*T
    let s:=w.b-S
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T*V^(1-(1/2:ℝ)/6000)
    let p:=w.history (Fin.last n)
    let j:=p.layer
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I:=Finset.Icc ⌈(j.u+2*j.age*V)/step⌉ ⌊(j.v-2*j.age*V)/step⌋

    ∀ (m : ℕ) (Y : ℤ→ℝ→ℝ),0<m → V^(1/24000:ℝ)/2≤(m:ℝ) → (m:ℝ)≤V^(1/24000:ℝ) →
    (∀ i∈I,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
        (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ rp:0<rad,∃ (F:Finset (ℤ×ℤ)) (J:{P // P∈F}→Finset ℕ) (l r:{P // P∈F}→ℕ→ℝ),
    let chart:=fun (P:{P // P∈F}) n=>(⟨Y (P.val.1*(m:ℤ)),s,l P n,r P n,V,rad,rp⟩:MacroFlankGateChart j)
    (∀ ξ:{P // P∈F}→ℕ→ℝ→ℝ,(∀ P,∀ n∈J P,(chart P n).Selected Φ (ξ P n)) →
      (∑ P,∑ n∈J P,∫ t in (s+l P n)..(s+r P n),(chart P n).gated Φ (ξ P n) t)≤C₀*T*V^(3-1/28000:ℝ)) ∧
    (∀ P,∀ n∈J P,let k:=P.val.1*(m:ℤ)
      k∈I ∧ T≤l P n ∧ l P n≤r P n ∧ r P n≤S ∧
      ∀ q∈Icc (l P n) (r P n),
      (j.u+2*j.age*V≤Y k q-4*rad-2*h*V-V*q ∧ Y k q+4*rad+2*h*V+V*q≤j.v-2*j.age*V) ∧
      MacroFlankRealWingOscillation j (s+q) (Y k q) V h rad) ∧
    ∀ q∈Icc T S,∀ i∈I,i%(m:ℤ)=0 → |Y i q-(o+j.speed*j.epoch)|≤(12288*Γ+1)*(V*T) →
    (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad≤|Y k q-Y i q|) →
    ∀ x,s+q∈Icc p.start p.finish → |x-p.center (s+q)|≤3*p.width →
      |Y i q-(x-j.speed*(s+q-j.epoch))|≤h*V →
      ∃ (P:{P // P∈F}) (n:ℕ),n∈J P ∧ q∈Icc (l P n) (r P n) ∧ Y (P.val.1*(m:ℤ)) q=Y i q

end KS.Stability
