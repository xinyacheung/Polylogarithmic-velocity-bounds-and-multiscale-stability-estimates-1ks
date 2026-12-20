import KS.Stability.Estimates.IntegratedPhysicalShell
import KS.Stability.PhysicalSpace.ActualChildGraphRate
import KS.Stability.Clamped.ReverseMotherShell
import KS.Stability.Estimates.CutoffNearData
import KS.Stability.Estimates.ShellGraphProduct
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def movingWall (l v : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => l+v*t,continuous_const.add (continuous_const.mul continuous_id)⟩
set_option maxHeartbeats 850000 in
def ActualNearDaviesClaim {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} (lm lc vm vc m d Mm Mc : ℝ)
    (_hs : 0<s) (hd : 0<d) (hm : 0<m) (f g : CellL2)  : Prop :=
    let a := movingWall lm vm
    let b := movingWall lc vc
    let md := ContinuousMap.const ℝ m
    let cd := ContinuousMap.const ℝ d
    ∀ (hn : ∀ t ∈ Icc 0 T.val,Ioc (b t) (b t+d) ⊆ Ioc (a t) (a t+m)),
    let D : NestedWallFamily T := fixedNestedFamily (T := T) a b md cd (fun _ _ => ⟨hm,hd⟩) hn
    let t0 : TimeInterval T := ⟨0,le_rfl,T.property⟩
    let t1 : TimeInterval T := ⟨T.val,T.property,le_rfl⟩
    ∀ (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc 0 Mc f)
      (Y : ClampedEvolution φ hφ s D.motherLeft D.motherWidth vm 0 Mm (D.forward t0 f))
      (_hM : ∀ t : TimeInterval T,∀ z ∈ Icc (0:ℝ) 1,deriv (physicalKSHeightSlope φ hφ (s+t.val)) (a t.val+m*z) ≤ Mm)
      (q x y : C(ℝ,ℝ)) (_hq : ∀ z,HasDerivAt q (x z) z) (_hx : ∀ z,HasDerivAt x (y z) z)
      (_hqz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (b t) d (a t) m q)
      (_hxz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (b t) d (a t) m x)
      (_hyz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (b t) d (a t) m y)
      (kc k κ lo hi K1 K2 δ : ℝ) (_hc : 1≤kc) (_hck : kc≤k) (_hκ : 0≤κ) (_hfreq : |κ| ≤m*k)
      (_h1 : 0≤K1) (_h2 : 0≤K2) (_hX : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤d*K1)
      (_hY : ∀ z ∈ Icc (0:ℝ) 1, |y z|≤d^2*K2)
      (_huc : ∀ t : TimeInterval T,∀ z : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (b t.val+d*z.val)-vc|≤kc^3)
      (_hum : ∀ t : TimeInterval T,∀ z : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (a t.val+m*z.val)-vm|≤k^3)
      (I J : Set ℝ) (_hf : ∀ᵐ z ∂cellMeasure,z ∉ I → f z=0) (_hg : ∀ᵐ z ∂cellMeasure,z ∉ J → g z=0)
      (_hI : ∀ z ∈ I,q z=1) (_hJ : ∀ z ∈ J,q z=1)
      (_hcap : ∀ z ∈ J,lo≤(b T.val+d*z-a T.val)/m ∧ (b T.val+d*z-a T.val)/m≤hi),
    let L := normalizedAffineTilt κ (κ*hi)
    let R := normalizedAffineTilt (-κ) (-κ*lo)
    (∀ r ∈ Icc 0 T.val,∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
       δ≤L ((b r+d*z-a r)/m) ∨ δ≤R ((b r+d*z-a r)/m)) →
    |inner ℝ (W.path t1) g-inner ℝ (Y.path t1) (D.forward t1 g)| ≤
      78*((6+k)*K1+2*K2)*Real.exp (129*k^4*T.val-δ)*‖f‖*‖g‖

theorem actual_near_davies_comparison {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} (lm lc vm vc m d Mm Mc : ℝ)
    (hs : 0<s) (hd : 0<d) (hm : 0<m) (f g : CellL2) :
    ActualNearDaviesClaim (T := T) (φ := φ) (hφ := hφ) lm lc vm vc m d Mm Mc hs hd hm f g := by
  unfold ActualNearDaviesClaim
  intro a b md cd hn D t0 t1 W Y hM q x y hq hx hqz hxz hyz kc k κ lo hi K1 K2 δ hc hck hκ hfreq h1 h2 hX hY huc hum I J hf hg hI hJ hcap L R hsep
  have hk := hc.trans hck
  obtain ⟨V⟩ := reverse_clamped_energy_solution φ hφ s hs D.motherLeft D.motherWidth D.mother_pos vm 0 Mm hM (D.forward t1 g)
  have he := actual_near_block_endpoints D φ hφ s hs vc 0 Mc vm 0 Mm q f g
    (cutoff_on_near_data q I hI f hf) (cutoff_on_near_data q J hJ g hg) W Y V
  have wall (l v t : ℝ) : HasDerivAt (movingWall l v) v t := by
    simpa [movingWall] using ((hasDerivAt_id t).const_mul v).const_add l
  have pc := actual_child_graph_rate (left := lc) (d := d) W hs hd kc hc huc
  have pm := reverse_receiver_mother_jet_square (left := lm) (d := m) V hs hm κ lo hi k hκ hk hfreq hum D J g rfl hg hcap
  have H := integrated_physical_shell a b m d vm vc Mc Mm hd hm hs f (D.forward t1 g)
    W V hn (fun t _ => ⟨wall lm vm t,wall lc vc t⟩) q x y L R hq hx hqz hxz hyz k K1 K2 δ hk h1 h2 hX hY hsep
    (fun r hr z hz => (huc ⟨r,hr⟩ ⟨z,hz⟩).trans (pow_le_pow_left₀ (zero_le_one.trans hc) hck 3))
  rw [he]
  apply H.trans
  apply shell_graph_product _ _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hc) hck 4) (by norm_num : (0:ℝ)≤129)) T.property) pc
  dsimp only at pm
  rw [show 128*k^4+k^4=129*k^4 by ring] at pm
  exact pm
end KS.Stability