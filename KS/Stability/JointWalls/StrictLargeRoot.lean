import KS.Stability.JointWalls.StrictCompleteRoot
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The receiving amplitude is chosen after a uniform minimum useful for the terminal estimate. -/
def JointWallLargeRootRate (R : ℝ≥0) (m d α κ ct r : ℝ) : Prop :=
  ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
    ∀ (M : ℝ),m≤M → ∀ (p : HLProtectedReceiver φ hφ M d α),
      p.layer.speed=0 → p.center=(fun _=>0) → 0<p.width →
      ∀ (s : ℝ) (T : ℝ≥0) (der : ℝ) (U : CanonicalWallCell φ hφ s T der),
        p.start≤s → s+T.val≤p.finish → T.val=ct*M^(d-κ) →
        U.l= -3*p.width → U.d=6*p.width → U.v=0 → U.e=0 →
        let W:=fun t=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1=>p.layer) t) (-3*p.width) (6*p.width)
        ‖jointWallConjugatedFlow (W s) (W (s+T.val)) U.S‖≤Real.exp (r*T.val)

theorem joint_wall_strict_pair_from_large_root (R : ℝ≥0) (m A σ d α κ ct r : ℝ) (m1 : 1≤m) (hsig : 0≤σ)
    (hA : 0≤A) (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0<ct) (hr : 0≤r)
    (background : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∃ M : ℝ,1≤M ∧ M≤A*(1+Real.log (2+((δ:ℝ)+H.val)))^σ ∧
        ∀ s∈Icc (2+(δ:ℝ)) (2+(δ:ℝ)+H.val),∀ x, |physicalKSHeightSlope φ hφ s x|≤M)
    (full : JointWallLargeRootRate R m d α κ ct r) :
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨B,Γ,B0,Γ0,root⟩:=joint_wall_true_root_price (max A m) σ d α κ ct r (hA.trans (le_max_left ..)) hd hα hκ hct hr
  apply joint_wall_strict_pair_from_root_grid R B Γ B0 Γ0
  intro φ hφ rad δ H δp δ1
  obtain ⟨M₀,_,price,cap⟩:=background φ hφ rad δ H δp δ1
  let M := max m M₀
  have large : m≤M := le_max_left ..
  have hM := m1.trans large
  let f := (1+Real.log (2+((δ:ℝ)+H.val)))^σ
  have non : 0≤(δ:ℝ)+H.val := add_nonneg δ.2 H.2
  have lg := Real.log_nonneg (show 1≤2+((δ:ℝ)+H.val) by linarith only [non])
  have f1 : 1≤f := Real.one_le_rpow (by linarith) hsig
  have amp : M≤max A m*f := max_le ((le_max_right ..).trans (le_mul_of_one_le_right (hA.trans (le_max_left ..)) f1))
    (price.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans f1)))
  have slope (s : ℝ) (hs : s∈Icc (2+(δ:ℝ)) (2+(δ:ℝ)+H.val)) (x : ℝ) := (cap s hs x).trans (le_max_right m M₀)
  apply Filter.Eventually.of_forall
  intro n
  let box:=(n:ℝ)+1
  let a:=2+(δ:ℝ)
  let entry:=a+(M^d+4)
  have ap : 0<a:=by dsimp only [a];positivity
  have bp : 0<box:=by dsimp only [box];positivity
  apply root a H box ((δ:ℝ)+H.val) M ap bp (le_add_of_nonneg_left δ.property) hM amp slope
  intro j P js je age θ jv domain past room
  have inside (x : ℝ) (hx : |x-0|≤3*box) : x∈Icc (-3*box) (3*box) := by
    rw [sub_zero] at hx
    have le:=abs_le.mp hx
    exact ⟨by linarith only [le.1],le.2⟩
  let p : HLProtectedReceiver φ hφ M d α :=
    ⟨j,P,entry,a+H.val,fun _=>0,box,age,θ,jv,fun t ht x hx=>domain t ht x (inside x hx),
      fun t ht x _=>by simpa only [js] using past t ht x,
      fun t ht x hx=>by
        have data:=room t ht x (inside x hx)
        simpa only [age,js,zero_mul,sub_zero] using data⟩
  exact full φ hφ rad M large p js rfl bp

end KS.Stability
