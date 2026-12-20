import KS.Stability.Reverse.JointLocalParentGrid
import KS.Stability.Reverse.JointLocalProtectedGridRays
import KS.Stability.Reverse.JointLocalWingOscillation
open Set Filter MeasureTheory
namespace KS.Stability

/-- Single fixed grid for every receiver band and every pair of actual
short feet at the observation time. An empty arrival band forces the
complete two-sided oscillation estimate. -/
theorem reverse_joint_local_isolated_grid (H : ℝ→ℝ→ℝ)
    {a b h T r o s L R M : ℝ} (ab : a≤b) (hp : 0<h) (Tp : 0<T)
    (rp : 0<r) (sp : 0<s) (mp : 0≤M)
    (belt : Icc (L-M*T) (R+M*T)⊆Icc a b)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (lip : ∀ t∈Icc 0 T,∀ x∈Icc a b,∀ y∈Icc a b, |H t x-H t y|≤M*|x-y|)
    (close : ∀ t∈Icc 0 T,0<t → ∀ x∈Icc (L-M*T) (R+M*T),
      |finiteProtectedHLValue (H t) a b h x-finiteProtectedHLValue (H 0) a b (h+t) x|≤h*r^2*t) :
    let ρ := r*Real.sqrt T
    let δ := h*ρ
    let B := (h+8*T)*ρ
    ∃ Z : ℤ→ℝ→ℝ,
      (∀ j : ℤ,o+j*s∈Icc L R → Z j 0=o+j*s ∧ AbsolutelyContinuousOnInterval (Z j) 0 T ∧
        (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z j t-Z j u|≤M*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z j)) ∧
      ∀ lo hi : ℝ, L≤lo-δ-M*T → hi+δ+M*T≤R →
      (∀ j : ℤ,o+j*s∈Icc L R → Z j T∉Icc (lo-δ-B) (hi+δ+B)) →
      ∀ x∈Icc lo hi,∀ y∈Icc lo hi,∀ v∈Icc a b,∀ w∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction (H T) h x v≤shallowForesightAction (H T) h x z) →
      (∀ z∈Icc a b,shallowForesightAction (H T) h y w≤shallowForesightAction (H T) h y z) →
      |(x-v)/h-(y-w)/h|≤max (s/T) ((hi-lo)/(h+T))+6*ρ := by
  intro ρ δ B
  obtain ⟨Z,grid⟩ := reverse_joint_local_parent_grid H (o:=o) (s:=s) ab hp Tp mp belt hc lip
  refine ⟨Z,grid,?_⟩
  intro lo hi low high avoid x hx y hy v hv w hw vm wm
  have slice (t : ℝ) (ht : t∈Icc 0 T) : ContinuousOn (H t) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  have last : T∈Icc 0 T := ⟨Tp.le,le_rfl⟩
  have first : (0:ℝ)∈Icc 0 T := ⟨le_rfl,Tp.le⟩
  have ρp : 0<ρ := mul_pos rp (Real.sqrt_pos.mpr Tp)
  have δp : 0<δ := mul_pos hp ρp
  have E : 0≤h*r^2*T := by positivity
  have BP : 0≤B := mul_nonneg (by positivity) ρp.le
  have nM := mul_nonneg mp Tp.le
  have view : Icc (lo-δ) (hi+δ)⊆Icc (L-M*T) (R+M*T) := by
    apply Icc_subset_Icc <;> linarith only [low,high,nM]
  have rays := reverse_joint_local_protected_grid_rays H (H 0) Z ab hp Tp.le rp M mp slice
    (slice 0 first) (lip 0 first) belt (show lo-δ-M*T≥L ∧ hi+δ+M*T≤R from ⟨low,high⟩) close (by
      intro j hj
      obtain ⟨l,c,b,v⟩ := grid j hj
      exact ⟨l,c,fun t ht => by simpa only [sub_zero,abs_of_nonneg ht.1] using b t ht 0 first,v⟩)
  have out := reverse_joint_local_wing_oscillation (H T) (H 0) ab hp Tp δp sp E BP
    (slice T last) (slice 0 first) (fun j => Z j T) (fun x hx => close T last Tp x (view hx))
    rays avoid x hx y hy v hv w hw vm wm
  have scale : (h*r^2*T)/δ=ρ := by
    apply (div_eq_iff δp.ne').2
    dsimp only [δ,ρ]
    nlinarith only [congrArg (fun z : ℝ => h*r^2*z) (Real.sq_sqrt Tp.le)]
  have ds : δ/(2*h)=ρ/2 := by dsimp only [δ]; field_simp
  have dl : δ/(2*(h+T))≤δ/(2*h) := div_le_div_of_nonneg_left δp.le (by positivity) (by linarith)
  apply out.trans
  apply max_le
  · have A := le_max_left (s/T) ((hi-lo)/(h+T))
    nlinarith only [A,ds,dl,scale,show 2*(h*r^2*T)/δ=2*((h*r^2*T)/δ) by ring]
  · have A := le_max_right (s/T) ((hi-lo)/(h+T))
    nlinarith only [A,ds,scale,show 4*(h*r^2*T)/δ=4*((h*r^2*T)/δ) by ring,
      show 2*δ/h=4*(δ/(2*h)) by ring]

end KS.Stability
