import KS.Stability.Flanks.StrongGrid
import KS.Stability.Flanks.WeakOrOneMarker
import KS.Stability.Flanks.TwoClocks
import KS.Stability.Flanks.PaidFromGood
import KS.Stability.Flanks.MacroPhysicalFlankLocalToFull
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "δ₀" => (2/1000000:ℝ)

def MacroMarkedPhysicalFit {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {amps : ℕ→ℝ} {n : ℕ} {d : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ amps n d α₀)
    (Γ B ε : ℝ) : Prop :=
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
    ∃ shape : Set ℝ,MeasurableSet shape ∧
      B*V^(4/3+4*c₀)*((volume.restrict (Ioc w.a w.b)).real shape)≤
        3*(V^(4/3-α₀-2*κ₀)/512)/8*(w.b-w.a) ∧
      ∀ t∈Ioo w.a w.b,t∉shape → ∀ (rp : 0<V^(-1/3+δ₀)) {u du z : CellL2},CellZeroTraceJet u du z →
      let l:=w.L t
      let r:=l+w.D t
      let R:=V^(-1/3+δ₀)
      let grid:=Finset.Icc (⌊l/R⌋-1) (⌊r/R⌋+1)
      let χ:=macroFlankLatticeHat R
      let q:=physicalTwoFlankWeight φ hφ R rp (V^(1-c₀)) (31/25) (5/4)
      let b:=fun x=> -(Real.log (q t x))/2
      let U:=physicalKSHeightSlope φ hφ t
      let slope:=fun x=>deriv (fun y=>∑ i,((w.history i).layer).observe 0 0 y t) x+deriv b x
      let mat:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
      let Q:=fun x=>physicalFiniteSignedWeakPressure (fun i=>(w.history i).layer) 0 0 (t,x)+mat x
      let col:=fun x=>Real.exp ((∑ i,((w.history i).layer).observe 0 0 x t)+b x)*((Real.sqrt (w.D t))⁻¹*jetRep z ((x-l)/(w.D t)))
      let η:=V^(4/3-α₀-2*κ₀)/512

      ∀ v∈grid,(∃ x∈Icc l r,χ v x≠0 ∧ ¬receiverWeakFlankPoint φ hφ c₀ δ₀ V t x) →
        let q:=t-s
        let drift:=j.speed*(t-j.epoch)
        (∃ i∈I,i%(m:ℤ)=0 ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
          receiverStrongFeet H T S j.u j.v h (2*h*(V^(1-1/1000000:ℝ)/8)) q (Y i q) ∧
          (∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp t (Y i q+drift)) ∧
          (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
          (∀ x∈Icc (w.L t) (w.L t+w.D t),(χ v) x≠0 → |Y i q-(x-drift)|≤h*V+2*R) ∧
          (∀ x∈Icc (w.L t) (w.L t+w.D t),(χ v) x≠0 → ¬receiverWeakFlankPoint φ hφ c₀ δ₀ V t x → |Y i q-(x-drift)|≤h*V)) →
          let X:=fun x=>χ v x*col x
          macroFlankForm slope Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -η*(∫ x,(X x)^2)
end KS.Stability
