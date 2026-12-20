import KS.Stability.JointWalls.CanonicalSteps
import KS.Stability.JointWalls.Comparison
import KS.Stability.JointWalls.TransferReceiver
import KS.Stability.JointWalls.ClippedGeometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
/-- A single genuine generation comparison on the shared canonical
array. Each side is the forward operator used again by its neighbors. -/
theorem joint_wall_generation {m n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (M : Fin m → ℝ) (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j))
    (jc jm : Fin m) (lc dc lm dm : ℝ → ℝ) (x y : CellL2) (I J : Set ℝ)
    (ψ : Fin 4 → C(ℝ,ℝ)) (o u w h κ k B₁ B₂ : ℝ) (hw : 0<w) (hh : h≤w) (hκ : 0≤κ) (hkκ : |κ|≤k)
    (hk : 1≤k) (b₁ : 0≤B₁) (b₂ : 0≤B₂) (ord : Monotone time) (start : 0<time 0)
    (clock : ∀ i,time i.castSucc+(T i).val=time i.succ)
    (der : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (zero : ∀ i z,2 < |z| → ψ i z=0) (one : ∀ z,|z|≤1 → ψ 0 z=1)
    (flat : ∀ z,|z|<1 → ψ 1 z=0 ∧ ψ 2 z=0) (d₁ : ∀ x,|ψ 1 x|≤B₁) (d₂ : ∀ x,|ψ 2 x|≤B₂)
    (charts : ∀ i r,r∈Icc 0 (T i).val →
      let t := time i.castSucc+r
      lc t=(U jc i).l+(U jc i).v*r ∧ dc t=(U jc i).d+(U jc i).e*r ∧
      lm t=(U jm i).l+(U jm i).v*r ∧ dm t=(U jm i).d+(U jm i).e*r)
    (wide : ∀ t∈Icc (time 0) (time (Fin.last n)),0<dm t ∧ 0<dc t)
    (clip : ∀ t∈Icc (time 0) (time (Fin.last n)),lc t=max (lm t) (o+u*t-3*w) ∧
      lc t+dc t=min (lm t+dm t) (o+u*t+3*w))
    (cap : ∀ t∈Icc (time 0) (time (Fin.last n)),∀ z∈Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ t (lc t+dc t*z)-u|≤k^3 ∧ |physicalKSHeightSlope φ hφ t (lm t+dm t*z)-u|≤k^3)
    (sx : ∀ᵐ z ∂cellMeasure,z∉I → x z=0) (sy : ∀ᵐ z ∂cellMeasure,z∉J → y z=0)
    (near₀ : ∀ z∈I,|lc (time 0)+dc (time 0)*z-(o+u*time 0)|≤w)
    (nearT : ∀ z∈J,let t := time (Fin.last n); lc t+dc t*z∈Icc (o-h+u*t) (o+h+u*t)) :
    let a := time 0
    let b := time (Fin.last n)
    let A := fun t => wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)
    let Fc := wallForwardNodes (fun i => (U jc i).S)
    let Fm := wallForwardNodes (fun i => (U jm i).S)
    |inner ℝ (Fc (Fin.last n) x) y-inner ℝ (Fm (Fin.last n) (A a x)) (A b y)| ≤
      78*((6+k)*(B₁/w)+2*(B₂/w^2))*Real.exp (129*k^4*(b-a)-κ*(w-h))*‖x‖*‖y‖ := by
  intro a b A Fc Fm
  let G := wallReverseNodes (fun i => (U jm i).S)
  let f := fun i => Fc i x
  let g := fun i => G i (A b y)
  let P := fun i : Fin n => jointCanonicalLeaf (U jc i) (U jm i) (f i.castSucc) (g i.succ)
  have f0 : f 0=x := by simp [f,Fc,wallForwardNodes]
  have gT : g (Fin.last n)=A b y := by simp [g,G,wallReverseNodes]
  have traces := joint_wall_canonical_steps time T M U jc jm x (A b y)
  have F (i : Fin n) : (P i).f=f i.castSucc ∧ (P i).W.path (terminalTime (P i).duration)=f i.succ :=
    ⟨rfl,(traces i).2.2.2.2.2.2.2.2.2.2.2.1⟩
  have V (i : Fin n) : (P i).V.physicalPath (initialTime (P i).duration)=g i.castSucc ∧ (P i).g=g i.succ :=
    (traces i).2.2.2.2.2.2.2.2.2.2.2.2
  have ab : a≤b := ord (Fin.zero_le _)
  have global (i : Fin n) (r : ℝ) (hr : r∈Icc 0 (T i).val) : time i.castSucc+r∈Icc a b :=
    ⟨(ord (Fin.zero_le _)).trans (by linarith only [hr.1]),(show time i.castSucc+r≤time i.succ by linarith only [hr.2,clock i]).trans (ord (Fin.le_last _))⟩
  have pos (i : Fin n) : 0<(P i).start := start.trans_le (ord (Fin.zero_le i.castSucc))
  have wids (i : Fin n) (r : TimeInterval (T i)) :
      0<affineWall (T i) (P i).dc (P i).ec r ∧ 0<affineWall (T i) (P i).dm (P i).em r := by
    obtain ⟨_,d,_,D⟩ := charts i r.val r.property
    exact ⟨((wide _ (global i _ r.property)).2).trans_eq d,((wide _ (global i _ r.property)).1).trans_eq D⟩
  have nested : Ioc (lc b) (lc b+dc b) ⊆ Ioc (lm b) (lm b+dm b) := by
    intro z hz
    obtain ⟨l,r⟩ := clip b ⟨ab,le_rfl⟩
    exact ⟨lt_of_le_of_lt ((le_max_left ..).trans_eq l.symm) hz.1,hz.2.trans (r.trans_le (min_le_left ..))⟩
  have recv := joint_wall_transfer_receiver lc dc lm dm b o h u κ hκ (wide b ⟨ab,le_rfl⟩).2
    (wide b ⟨ab,le_rfl⟩).1 nested J y sy nearT
  change motherEndpointEnergy lm (fun t => lm t+dm t) (o+h) (o-h) u κ b (A b y)≤2*‖y‖^2 at recv
  rw [←gT] at recv
  have raw := joint_wall_tube_estimate P time f g lm (fun t => lm t+dm t) (o+h) (o-h) u κ k hk hkκ ord
    (fun i => ⟨rfl,clock i⟩) F V pos wids (by
      intro i
      obtain ⟨_,_,l,d⟩ := charts i 0 ⟨le_rfl,(T i).property⟩
      obtain ⟨_,_,L,D⟩ := charts i (T i).val ⟨(T i).property,le_rfl⟩
      simp only [add_zero,mul_zero] at l d
      exact ⟨l,(add_sub_cancel_left _ _).trans d,L,(add_sub_cancel_left _ _).trans D⟩) (by
      intro i P' r z
      obtain ⟨l,d,L,D⟩ := charts i r.val r.property
      change |physicalKSHeightSlope φ hφ (time i.castSucc+r.val)
        ((U jc i).l+(U jc i).v*r.val+((U jc i).d+(U jc i).e*r.val)*z.val)-u|≤k^3 ∧
        |physicalKSHeightSlope φ hφ (time i.castSucc+r.val)
        ((U jm i).l+(U jm i).v*r.val+((U jm i).d+(U jm i).e*r.val)*z.val)-u|≤k^3
      simpa only [l,d,L,D] using cap _ (global i _ r.property) z.val z.property)
    ‖y‖ recv lc dc lm dm ψ o w (B₁/w) (B₂/w^2) (κ*(w-h))
      (div_nonneg b₁ hw.le) (div_nonneg b₂ (sq_nonneg _)) (norm_nonneg _) (by
        intro i
        exact (P i).clipped_geometry lc dc lm dm ψ o u w (o+h) (o-h) κ k B₁ B₂ h (pos i) hw hk hκ b₁ b₂ le_rfl le_rfl der zero flat d₁ d₂
          (fun r hr => wide _ (global i r hr)) (charts i) (fun r hr => clip _ (global i r hr))
          (fun r hr z hz => (cap _ (global i r hr) z hz).1))
  have H := joint_wall_canonical_conservation (fun i => (U jm i).S) (A a x) (A b y) (Fin.last n)
  change inner ℝ (Fm (Fin.last n) (A a x)) (g (Fin.last n))=inner ℝ (A a x) (g 0) at H
  rw [gT] at H
  have idn := joint_wall_comparison lc dc lm dm (ψ 0) o u w a b x (f (Fin.last n)) (Fm (Fin.last n) (A a x))
    (g 0) y I J (fun z hz => one _ (by rw [abs_div,abs_of_pos hw]; exact (div_le_one hw).mpr (near₀ z hz)))
    (fun z hz => one _ (by
      rw [abs_div,abs_of_pos hw]
      apply (div_le_one hw).mpr
      have ⟨L,R⟩ := nearT z hz
      exact abs_le.mpr ⟨by linarith only [L,hh],by linarith only [R,hh]⟩))
    sx sy (wide b ⟨ab,le_rfl⟩).2 (wide b ⟨ab,le_rfl⟩).1 nested H
  rw [f0,gT] at raw
  exact (congrArg abs idn).trans_le raw
end KS.Stability