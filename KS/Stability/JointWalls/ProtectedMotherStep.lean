import KS.Stability.JointWalls.PhysicalMixedStep
import KS.Stability.JointWalls.ProtectedGridCells
import KS.Stability.JointWalls.PhysicalPairForward
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1500000 in
/-- The actual mixed Schur step with both physical energy qualifications
deduced from the same inherited mother domain. Only the deep propagation
or shallow full-window induction remains in each selected channel. -/
theorem joint_wall_protected_mother_step {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ Γ₀ m₀ K : ℝ,0≤Γ₀ ∧ 1<m₀ ∧ 0≤K ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {m n : ℕ} (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (der : ℝ)
    (U : (c : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) der)
    (L D : Fin m → ℝ → ℝ) (mom : Fin m) (V₀ : ℝ) (N : ℕ)
    (p : (i : Fin (N+1)) → HLProtectedReceiver φ hφ (scaleAmplitude V₀ (κ/2000) i.val) d α)
    (base ℓ k W P Γ ct rate rough : ℝ),
    let a:=t 0
    let b:=t (Fin.last n)
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let V:=scaleAmplitude V₀ (κ/2000) N
    let v:=V^(1-κ/2000)
    let h:=ct*v^(d-κ)
    let B:=fun c s=>ancestorPhysical (Anc s) (L c s) (D c s)
    let GN:=fun c=>jointWallConjugatedFlow (B c a) (B c b) (wallForwardNodes (fun i=>(U c i).S) (Fin.last n))
    let vm:=(p (Fin.last N)).layer.speed
    let grid:=fun s=>motherGridIndices (L mom s) (D mom s) (base+vm*s) ℓ
    1≤V₀ → m₀≤V → 1≤k → k^3=2*V → Γ₀≤Γ → 192≤P → 0<ct → 0≤rate → 0≤rough → 0<ℓ →
    Monotone t → 0<a → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ c i r,r∈Icc 0 (T i).val → L c (t i.castSucc+r)=(U c i).l+(U c i).v*r ∧ D c (t i.castSucc+r)=(U c i).d+(U c i).e*r) →
    (∀ c s,s∈Icc a b → 0<D c s) → (∀ i,|(U mom i).v| * (T i).val≤1 ∧ |(U mom i).v+(U mom i).e| * (T i).val≤1) →
    (∀ i,Icc a b⊆Icc (p i).start (p i).finish) →
    (∀ i s,s∈Icc a b → ∀ x∈Icc (L mom s) (L mom s+D mom s), |x-(p i).center s|≤3*(p i).width) →
    Γ*k^4*(b-a)+Real.log 2≤k*ℓ →
    (∀ i∈grid b,∀ z∈grid a,(i-z).natAbs≤1 → ∃ Q : StoppedGridPair φ hφ L D mom a b base vm ℓ k i,
      W≤Q.W ∧ |Q.u-vm|≤V ∧ 8*Γ*k^4*(b-a)≤k*Q.W ∧
      (‖GN Q.child‖≤Real.exp (rate*(b-a)) ∨ JointWallChildSlices (φ:=φ) (hφ:=hφ) (fun r=>(U Q.child r).S) t Anc
        (L Q.child) (D Q.child) v α d rate (rough*V^(4/3:ℝ)) h)) →
    ‖GN mom‖≤Real.exp (rate*(b-a)+v^(d+4/3-α)/4+rough*V^(4/3:ℝ)*h+
      Real.log (9+432*P*K*Real.exp (-(k*W)/16))) := by
  have g : 0<κ/2000 ∧ κ/2000<1:=⟨by linarith only [hk],by linarith only [hk₁]⟩
  obtain ⟨C,m,K,c1,m1,k0,step⟩:=joint_wall_actual_mixed_step hα g hk.le hκ hE
  obtain ⟨E,E0,pro⟩:=joint_wall_protected_grid_cells hk hk₁ D1 budget
  obtain ⟨γ,m',γ0,m1',fwd⟩:=joint_wall_physical_pair_forward hk hk₁ D1 budget hα
  refine ⟨max γ (2*(C+E)),max m m',K,γ0.trans (le_max_left ..),m1.trans_le (le_max_left ..),k0,?_⟩
  intro φ hφ msize n t T der U L D mom V₀ N p base ℓ k W P Γ ct rate rough a b Anc V v h B GN vm grid
    V1 active k1 cube price pref tp rp rough0 ell ord pos clock charts wide small time space gap branches
  have amps (i : Fin (N+1)) : 1≤scaleAmplitude V₀ (κ/2000) i.val:=
    Real.one_le_rpow V1 (pow_nonneg (sub_nonneg.mpr g.2.le) _)
  have theta (i : Fin (N+1)) : (p i).layer.θ=(scaleAmplitude V₀ (κ/2000) i.val)^(-(2/3+α)):=by
    rw [(p i).weight];congr 1;ring
  have age (i : Fin (N+1)) : 1≤(p i).layer.age:=by rw [(p i).age];exact Real.one_le_rpow (amps i) (zero_le_one.trans D1)
  have protect:=pro (fun i : Fin (N+1)=>scaleAmplitude V₀ (κ/2000) i.val) p t T (U mom) (L mom) (D mom)
    k amps pos ord clock (charts mom) small (wide mom) time space cube
  have v0:=zero_le_one.trans (amps (Fin.last N))
  refine step t T (fun _=>der) U L D mom V₀ N (fun i=>(p i).layer) (fun i=>(p i).protection)
    base vm ℓ k W P Γ E d ct rate rough V1 ((le_max_left ..).trans active) theta (fun i=>(p i).amplitude.le) age
    k1 cube E0 ((le_max_right ..).trans price) pref tp rp rough0 ell ord pos clock charts wide gap
    (protect vm (by simp only [vm,sub_self,abs_zero];exact v0)) ?_
  intro i hi z hz near
  obtain ⟨Q,lower,off,delay,branch⟩:=branches i hi z hz near
  have off': |vm-Q.u|≤V:=by rwa [abs_sub_comm]
  exact ⟨Q,lower,branch,protect Q.u off',delay,fwd V₀ p t T U L D mom base vm ℓ k P Γ i Q V1
    ((le_max_right ..).trans active) k1 cube pref ((le_max_left ..).trans price) off' ord pos clock charts wide small time space⟩
end KS.Stability