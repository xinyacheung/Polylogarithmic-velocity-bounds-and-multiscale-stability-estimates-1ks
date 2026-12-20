import KS.Stability.JointWalls.GridLifts
import KS.Stability.JointWalls.UnitCut
import KS.Stability.SeparatedScales.SeparatedShellCost
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
structure StoppedGridPair {m : ℕ} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (L D : Fin m → ℝ → ℝ) (mother : Fin m) (a b base vm ℓ k : ℝ) (i : ℤ) where
  child : Fin m
  u : ℝ
  W : ℝ
  floor : 1≤W
  cells : 4*ℓ≤W
  move : |u-vm| *(b-a)≤W/4
  age : 1032*k^4*(b-a)≤k*W
  clip : ∀ t∈Icc a b,let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-u)*b
    L child t=max (L mother t) (o+u*t-3*W) ∧
    L child t+D child t=min (L mother t+D mother t) (o+u*t+3*W)
  speed : ∀ t∈Icc a b,∀ z∈Icc (0:ℝ) 1,
    |physicalKSHeightSlope φ hφ t (L child t+D child t*z)-u|≤k^3 ∧
    |physicalKSHeightSlope φ hφ t (L mother t+D mother t*z)-u|≤k^3
/-- Uniform in every mesh, physical chart, and supported block pair. Only
the true child forward norm is handed down by the induction. -/
theorem joint_wall_stopped_block :
    ∃ K : ℝ,0≤K ∧ ∀ {m n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (M : Fin m → ℝ) (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j))
    (L D : Fin m → ℝ → ℝ) (mother : Fin m) (base vm ℓ k N : ℝ) (i j : ℤ)
    (C : StoppedGridPair φ hφ L D mother (time 0) (time (Fin.last n)) base vm ℓ k i)
    (_ord : Monotone time) (_start : 0<time 0) (_clock : ∀ i,time i.castSucc+(T i).val=time i.succ)
    (_charts : ∀ j i r,r∈Icc 0 (T i).val → let t := time i.castSucc+r
      L j t=(U j i).l+(U j i).v*r ∧ D j t=(U j i).d+(U j i).e*r)
    (_wide : ∀ j t,t∈Icc (time 0) (time (Fin.last n)) → 0<D j t)
    (_hℓ : 0<ℓ) (_hk : 1≤k) (_near : (i-j).natAbs≤1) (_hN : 0≤N)
    (_child : ‖wallForwardNodes (fun r => (U C.child r).S) (Fin.last n)‖≤N)
    (p : CellL2),
    let a := time 0
    let b := time (Fin.last n)
    (∀ᵐ z ∂cellMeasure,z∉motherGridCell (L mother a) (D mother a) (base+vm*a) ℓ j → p z=0) →
      ‖cellBlock (motherGridCell (L mother b) (D mother b) (base+vm*b) ℓ i) (mother_grid_cell_measurable ..)
        (wallForwardNodes (fun r => (U mother r).S) (Fin.last n) p)‖≤
        (N+11232*K*Real.exp (-(k*C.W)/16))*‖p‖ := by
  obtain ⟨ψ,B,B',hB,hB',der,zero,one,flat,d₁,d₂⟩ := joint_wall_unit_cut
  let K := max B B'
  have hK : 0≤K := hB.trans (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro m n time T M U L D mother base vm ℓ k N i j C ord start clock charts wide hℓ hk near hN child p a b ps
  let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-C.u)*b
  let Fc := wallForwardNodes (fun r => (U C.child r).S) (Fin.last n)
  let Fm := wallForwardNodes (fun r => (U mother r).S) (Fin.last n)
  let fee := 11232*K*Real.exp (-(k*C.W)/16)
  have f0 : 0≤fee := by dsimp [fee]; positivity
  have hw : 0<C.W := zero_lt_one.trans_le C.floor
  have k0 := zero_le_one.trans hk
  apply cell_block_dual _ _ _ ((N+fee)*‖p‖) (by positivity)
  intro g gs
  have wids := fun t (ht : t∈Icc a b) => And.intro (wide mother t ht) (wide C.child t ht)
  obtain ⟨⟨x,lx,nx,sx⟩,⟨y,ly,ny,sy⟩⟩ := joint_wall_grid_lifts (L C.child) (D C.child) (L mother) (D mother)
    a b base vm C.u ℓ C.W i j (ord (Fin.zero_le _)) hℓ hw C.cells C.move near p g ps gs wids C.clip
  have raw := joint_wall_generation time T M U C.child mother (L C.child) (D C.child) (L mother) (D mother)
    x y _ _ ψ o C.u C.W (C.W/2) k k K K hw (by linarith) k0 (by rw [abs_of_nonneg k0]) hk hK hK ord start clock
    der zero one flat (fun x => (d₁ x).trans (le_max_left ..)) (fun x => (d₂ x).trans (le_max_right ..))
    (fun r t ht => ⟨(charts C.child r t ht).1,(charts C.child r t ht).2,(charts mother r t ht).1,(charts mother r t ht).2⟩)
    wids C.clip C.speed sx sy (fun z hz => le_of_lt hz) (by
      intro z hz
      change |L C.child b+D C.child b*z-(o+C.u*b)|<C.W/2 at hz
      change L C.child b+D C.child b*z∈Icc (o-C.W/2+C.u*b) (o+C.W/2+C.u*b)
      have ⟨lo,hi⟩ := abs_lt.mp hz
      exact ⟨by linarith only [lo],by linarith only [hi]⟩)
  dsimp only at raw lx ly
  rw [lx,ly,nx,ny] at raw
  have sep := separated_shell_cost k C.W (b-a) K hk C.floor hK C.age
  have ex : 129*k^4*(b-a)-k*(C.W-C.W/2)≤129*k^4*(b-a)-k*(C.W/4) := by
    nlinarith only [mul_nonneg k0 hw.le]
  have pay : |inner ℝ (Fc x) y-inner ℝ (Fm p) g|≤fee*‖p‖*‖g‖ := by
    apply raw.trans
    gcongr
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) (by positivity)).trans sep
  have native : |inner ℝ (Fc x) y|≤N*‖p‖*‖g‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [←nx,←ny]
    exact mul_le_mul_of_nonneg_right ((Fc.le_opNorm x).trans (mul_le_mul_of_nonneg_right child (norm_nonneg _))) (norm_nonneg _)
  have H := (abs_sub_le (inner ℝ (Fm p) g) (inner ℝ (Fc x) y) 0)
  rw [sub_zero,sub_zero,abs_sub_comm (inner ℝ (Fm p) g)] at H
  linarith only [H,pay,native]
end KS.Stability
