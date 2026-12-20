import KS.Stability.JointWalls.Generation
import KS.Stability.JointWalls.StoppedPartition
import KS.Stability.JointWalls.WeightedReceiver
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1800000 in
theorem joint_wall_weighted_generation {α g κ₀ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ₀) (hexp : 2*κ₀<α) (hE : 0<4/3-α-2*κ₀) :
    ∃ C m₀ : ℝ,1≤C ∧ 1<m₀ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {m n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (M : Fin m → ℝ) (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j))
    (jc jm : Fin m) (V₀ : ℝ) (N : ℕ) (j : Fin (N+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i)) (E₀ pref Γ : ℝ) (lc dc lm dm : ℝ → ℝ) (x y : CellL2) (I J : Set ℝ)
    (ψ : Fin 4 → C(ℝ,ℝ)) (o u w h κ k B₁ B₂ : ℝ) (_hw : 0<w) (_hh : h≤w) (_hκ : 0≤κ) (_hkκ : |κ|≤k)
    (_hk : 1≤k) (_b₁ : 0≤B₁) (_b₂ : 0≤B₂) (_ord : Monotone time) (_start : 0<time 0)
    (_clock : ∀ i,time i.castSucc+(T i).val=time i.succ)
    (_der : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (_zero : ∀ i z,2 < |z| → ψ i z=0) (_one : ∀ z,|z|≤1 → ψ 0 z=1)
    (_flat : ∀ z,|z|<1 → ψ 1 z=0 ∧ ψ 2 z=0) (_d₁ : ∀ x,|ψ 1 x|≤B₁) (_d₂ : ∀ x,|ψ 2 x|≤B₂)
    (_charts : ∀ i r,r∈Icc 0 (T i).val →
      let t := time i.castSucc+r
      lc t=(U jc i).l+(U jc i).v*r ∧ dc t=(U jc i).d+(U jc i).e*r ∧
      lm t=(U jm i).l+(U jm i).v*r ∧ dm t=(U jm i).d+(U jm i).e*r)
    (_wide : ∀ t∈Icc (time 0) (time (Fin.last n)),0<dm t ∧ 0<dc t)
    (_clip : ∀ t∈Icc (time 0) (time (Fin.last n)),lc t=max (lm t) (o+u*t-3*w) ∧
      lc t+dc t=min (lm t+dm t) (o+u*t+3*w))
    (_cap : ∀ t∈Icc (time 0) (time (Fin.last n)),∀ z∈Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ t (lc t+dc t*z)-u|≤k^3 ∧ |physicalKSHeightSlope φ hφ t (lm t+dm t*z)-u|≤k^3)
    (_sx : ∀ᵐ z ∂cellMeasure,z∉I → x z=0) (_sy : ∀ᵐ z ∂cellMeasure,z∉J → y z=0)
    (_near₀ : ∀ z∈I,|lc (time 0)+dc (time 0)*z-(o+u*time 0)|≤w)
    (_nearT : ∀ z∈J,let t := time (Fin.last n); lc t+dc t*z∈Icc (o-h+u*t) (o+h+u*t)),
    let a := time 0
    let b := time (Fin.last n)
    let Anc := jointWallPhysicalAncestor j
    let Hc := fun t => ancestorPhysical (Anc t) (lc t) (dc t)
    let A := fun t => wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)
    let f₀ := ancestorExp (Hc a) x
    let g₁ := ancestorExp (-(Hc b)) y
    let Fc := wallForwardNodes (fun i => (U jc i).S)
    let Fm := wallForwardNodes (fun i => (U jm i).S)
    let Gm := wallReverseNodes (fun i => (U jm i).S)
    let f := fun i => Fc i f₀
    let r := fun i => Gm i (A b g₁)
    let P := fun i : Fin n => jointCanonicalLeaf (U jc i) (U jm i) (f i.castSucc) (r i.succ)
    let EF := fun i => ‖ancestorExp (-(Hc (time i))) (f i)‖^2
    let V := scaleAmplitude V₀ g N
    let rate := Γ*k^4
    1≤V₀ → m₀≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    k^3=2*V → 0≤E₀ → 2*(C+E₀)≤Γ → 192≤pref →
    (∀ i,let L := P i
      JointWallStoppedProtection j cert L.start L.duration.val L.lm L.dm L.vm L.em u V k E₀) →
    (∀ i,EF i.succ+(∫ r,((P i).weightedChild Anc r)^2 ∂timeMeasure (P i).duration)/pref≤
      EF i.castSucc*Real.exp (rate*(time i.succ-time i.castSucc))) →
    |inner ℝ (Fc (Fin.last n) f₀) g₁-inner ℝ (Fm (Fin.last n) (A a f₀)) (A b g₁)|≤
      pref*((6+k)*(B₁/w)+2*(B₂/w^2))*Real.exp (rate*(b-a)-κ*(w-h))*‖x‖*‖y‖ := by
  obtain ⟨C,m₀,hC,hm,part⟩ := joint_wall_stopped_partition hα hg hκ₀ hexp hE
  refine ⟨C,m₀,hC,hm,?_⟩
  intro φ hφ m n time T M U jc jm V₀ N j cert E₀ pref Γ lc dc lm dm x y I J ψ o u w h κ k B₁ B₂ hw hh hκ hkκ hk b₁ b₂ ord start clock der zero one flat d₁ d₂ charts wide clip cap sx sy near₀ nearT a b Anc Hc A f₀ g₁ Fc Fm Gm f r P EF V rate h0 hV wθ capA ages amp epos hΓ hP protect forward
  have f0 : f 0=f₀ := by simp [f,Fc,wallForwardNodes]
  have gT : r (Fin.last n)=A b g₁ := by simp [r,Gm,wallReverseNodes]
  have traces := joint_wall_canonical_steps time T M U jc jm f₀ (A b g₁)
  have F (i : Fin n) : (P i).f=f i.castSucc ∧ (P i).W.path (terminalTime (P i).duration)=f i.succ :=
    ⟨rfl,(traces i).2.2.2.2.2.2.2.2.2.2.2.1⟩
  have rev (i : Fin n) : (P i).V.physicalPath (initialTime (P i).duration)=r i.castSucc ∧ (P i).g=r i.succ :=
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
  have recv := joint_wall_weighted_receiver (Anc b) lc dc lm dm b o h u κ hκ (wide b ⟨ab,le_rfl⟩).2
    (wide b ⟨ab,le_rfl⟩).1 nested J y sy nearT
  dsimp only at recv
  rw [←joint_wall_receiver_mass_eq (Anc b) lm dm] at recv
  have fs : EF 0≤‖x‖^2 := by
    change ‖ancestorExp (-(Hc a)) (f 0)‖^2≤_
    rw [f0,show ancestorExp (-(Hc a)) f₀=x by simpa only [neg_neg] using ancestor_exp_inverse (-(Hc a)) x]
  have raw := part V₀ N j cert time P f r lc dc lm dm ψ o u w (o+h) (o-h) κ k (B₁/w) (B₂/w^2) (κ*(w-h)) E₀ pref Γ x y EF h0 hV wθ capA ages hk amp hkκ epos hΓ hP
    (div_nonneg b₁ hw.le) (div_nonneg b₂ (sq_nonneg _)) ord (fun i => ⟨rfl,clock i⟩) F rev (by
      intro i
      exact (P i).clipped_geometry lc dc lm dm ψ o u w (o+h) (o-h) κ k B₁ B₂ h (pos i) hw hk hκ b₁ b₂ le_rfl le_rfl der zero flat d₁ d₂
        (fun r hr => wide _ (global i r hr)) (charts i) (fun r hr => clip _ (global i r hr))
        (fun r hr z hz => (cap _ (global i r hr) z hz).1)) protect fs (sq_nonneg _) (by
      change jointWallReceiverMass (Anc b) (lm b) (dm b) b (o+h) (o-h) u κ (r (Fin.last n))≤2*‖y‖^2
      rw [gT];exact recv) forward
  have sx' : ∀ᵐ z ∂cellMeasure,z∉I → f₀ z=0 := by
    filter_upwards [sx,cell_mulC_ae (ancestorExpC (Hc a)) x] with z h e
    intro hn
    exact e.trans (by rw [h hn,mul_zero])
  have sy' : ∀ᵐ z ∂cellMeasure,z∉J → g₁ z=0 := by
    filter_upwards [sy,cell_mulC_ae (ancestorExpC (-(Hc b))) y] with z h e
    intro hn
    exact e.trans (by rw [h hn,mul_zero])
  have H := joint_wall_canonical_conservation (fun i => (U jm i).S) (A a f₀) (A b g₁) (Fin.last n)
  change inner ℝ (Fm (Fin.last n) (A a f₀)) (r (Fin.last n))=inner ℝ (A a f₀) (r 0) at H
  rw [gT] at H
  have idn := joint_wall_comparison lc dc lm dm (ψ 0) o u w a b f₀ (f (Fin.last n)) (Fm (Fin.last n) (A a f₀))
    (r 0) g₁ I J (fun z hz => one _ (by rw [abs_div,abs_of_pos hw]; exact (div_le_one hw).mpr (near₀ z hz)))
    (fun z hz => one _ (by
      rw [abs_div,abs_of_pos hw]
      apply (div_le_one hw).mpr
      have ⟨L,R⟩ := nearT z hz
      exact abs_le.mpr ⟨by linarith only [L,hh],by linarith only [R,hh]⟩))
    sx' sy' (wide b ⟨ab,le_rfl⟩).2 (wide b ⟨ab,le_rfl⟩).1 nested H
  rw [f0,gT] at raw
  exact (congrArg abs idn).trans_le raw
end KS.Stability
