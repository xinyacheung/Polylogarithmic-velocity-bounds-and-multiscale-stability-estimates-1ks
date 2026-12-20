import KS.Stability.JointWalls.ShallowPhysicalTube
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The spatial and temporal fractions are chosen once. They pay the
whole shallow tube, the literal stopped-pair age, and the Davies price. -/
theorem joint_wall_shallow_grid_constants (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx : ℝ,0<ct ∧ 0<cx ∧ 64*ct≤1 ∧ 256*cx≤1 ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx := by
  let cx := (1/512:ℝ)
  let ct := min (cx/2064) (cx/(16*(Γ+1)))
  have xp : 0<cx := by norm_num [cx]
  have dp : 0<16*(Γ+1) := by positivity
  have tp : 0<ct := lt_min (div_pos xp (by norm_num)) (div_pos xp dp)
  have f := (le_div_iff₀ (by norm_num : (0:ℝ)<2064)).mp (min_le_left (cx/2064) (cx/(16*(Γ+1))))
  have e := (le_div_iff₀ dp).mp (min_le_right (cx/2064) (cx/(16*(Γ+1))))
  change ct*2064≤cx at f
  change ct*(16*(Γ+1))≤cx at e
  refine ⟨ct,cx,tp,xp,?_,by norm_num [cx],by linarith only [f],?_⟩
  · have x1 : cx≤1 := by norm_num [cx]
    linarith only [f,x1,tp]
  · nlinarith only [e,tp]

/-- At the terminal grid centre, the actual clipped child and mother
bounds supplied by the physical shallow theorem construct the exact pair
required by near-block propagation on any common family of walls. -/
theorem joint_wall_shallow_native_pair {m : ℕ} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (L D : Fin m → ℝ → ℝ) (mother child : Fin m) (b base p q V κ h σ ct cx k : ℝ) (i : ℤ)
    (hV : 1≤V) (hp : 0<h) (sp : 0<σ) (tp : 0<ct) (econ : 2064*ct≤cx) (hk : 0≤κ)
    (kpos : 1≤k) (cube : k^3=2*V) (frame : |q|≤V) :
    let T := ct*h*σ
    let W := cx*h*V*σ
    let ℓ := W/4
    let a := b-T
    let X := base+(i:ℝ)*ℓ+ℓ/2+p*b
    let center := fun s=>X+(p+q)*(s-b)
    1≤W → (∀ s∈Icc a b,0≤D mother s ∧ 0≤D child s) →
    (∀ s∈Icc a b,L child s=max (L mother s) (center s-3*W) ∧
      L child s+D child s=min (L mother s+D mother s) (center s+3*W)) →
    (∀ s∈Icc a b,∀ x∈Icc (max (L mother s) (center s-3*W)) (min (L mother s+D mother s) (center s+3*W)),
      |physicalKSHeightSlope φ hφ s x-(p+q)|≤V^(1-κ/1000)) →
    (∀ s∈Icc a b,∀ x∈Icc (L mother s) (L mother s+D mother s),|physicalKSHeightSlope φ hφ s x-(p+q)|≤2*V) →
    ∃ Q : StoppedGridPair φ hφ L D mother a b base p ℓ k i,
      Q.child=child ∧ Q.u=p+q ∧ Q.W=W ∧ ∀ s∈Icc a b,∀ y∈Icc (0:ℝ) 1,
        |physicalKSHeightSlope φ hφ s (L child s+D child s*y)-Q.u|≤V^(1-κ/2000) := by
  intro T W ℓ a X center large width walls childcap mothercap
  have vp := zero_lt_one.trans_le hV
  have kt := zero_le_one.trans kpos
  have dt : b-a=T := by dsimp only [a];ring
  have tpos : 0≤T := (mul_pos (mul_pos tp hp) sp).le
  have scale : 2064*V*T≤W := by
    have H := mul_le_mul_of_nonneg_right econ (mul_pos (mul_pos hp vp) sp).le
    dsimp only [T,W]
    linarith only [show (2064*ct)*(h*V*σ)=2064*V*(ct*h*σ) by ring,show cx*(h*V*σ)=cx*h*V*σ by ring,H]
  have move : |p+q-p| *(b-a)≤W/4 := by
    rw [add_sub_cancel_left,dt]
    have fee := mul_le_mul_of_nonneg_right frame tpos
    nlinarith only [fee,scale,mul_nonneg vp.le tpos]
  have age : 1032*k^4*(b-a)≤k*W := by
    rw [dt,show k^4=k*(2*V) by rw [pow_succ,cube];ring]
    nlinarith only [mul_le_mul_of_nonneg_left scale kt]
  have pt (s : ℝ) (hs : s∈Icc a b) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) (c : Fin m) (dc : 0≤D c s) :
      L c s+D c s*y∈Icc (L c s) (L c s+D c s) :=
    ⟨le_add_of_nonneg_right (mul_nonneg dc hy.1),add_le_add (le_refl _) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 dc)⟩
  have raw (s : ℝ) (hs : s∈Icc a b) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :=
    childcap s hs (L child s+D child s*y) (by
      rw [←(walls s hs).1,←(walls s hs).2]
      exact pt s hs y hy child (width s hs).2)
  have smaller := Real.rpow_le_rpow_of_exponent_le hV (show 1-κ/1000≤(1:ℝ) by linarith)
  rw [Real.rpow_one] at smaller
  have speed (s : ℝ) (hs : s∈Icc a b) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      |physicalKSHeightSlope φ hφ s (L child s+D child s*y)-(p+q)|≤k^3 ∧
      |physicalKSHeightSlope φ hφ s (L mother s+D mother s*y)-(p+q)|≤k^3 := by
    rw [cube]
    exact ⟨(raw s hs y hy).trans (smaller.trans (by linarith only [vp])),mothercap s hs _ (pt s hs y hy mother (width s hs).1)⟩
  let Q : StoppedGridPair φ hφ L D mother a b base p ℓ k i :=
    ⟨child,p+q,W,large,by dsimp only [ℓ];linarith,move,age,fun s hs=>by
      have cen : base+(i:ℝ)*ℓ+ℓ/2+(p-(p+q))*b+(p+q)*s=center s := by dsimp only [center,X];ring
      simpa only [cen] using walls s hs,speed⟩
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  exact fun s hs y hy=>(raw s hs y hy).trans (Real.rpow_le_rpow_of_exponent_le hV (by linarith))
end KS.Stability