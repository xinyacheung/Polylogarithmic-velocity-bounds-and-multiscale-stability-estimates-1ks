import KS.Stability.Clamped.ReverseAncestorAffineCollar
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A common fine cell with small physical displacement of *both* walls
has a single laboratory rectangle for every ancestor's reverse-time test.
The two displacements are measured in the laboratory frame of the chart. -/
theorem joint_wall_stopped_collar {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s T l w v e ρ : ℝ)
    (sp : 0<s) (tp : 0≤T) (rp : 0<ρ)
    (width : ∀ r∈Icc (0:ℝ) T,0<w+e*r)
    (left : |v| * T≤ρ) (right : |v+e| * T≤ρ)
    (time : ∀ i t,t∈Icc s (s+T) → t∈Icc (j i).a (j i).b)
    (space : ∀ i r,r∈Icc (0:ℝ) T → ∀ x∈Icc (l+v*r-3*ρ) (l+w+(v+e)*r+3*ρ),
      x+0*(s+r-0)-(j i).speed*(s+r-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
        ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∀ a h,0<a → a<h → h<T → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorReverseChart s T l w v e)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀) := by
  intro a h ap ah hT
  have move (d r : ℝ) (hr : r∈Icc (0:ℝ) T) (small : |d| * T≤ρ) : |d*r|≤ρ := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)).trans small
  have w0 : 0<w := by simpa only [mul_zero,add_zero] using width 0 ⟨le_rfl,tp⟩
  let D:=1+w+2*ρ
  have Dpos : 0<D := by dsimp only [D];linarith only [rp,w0]
  let δ:=ρ/(2*D)
  have dp : 0<δ := div_pos rp (by positivity)
  have scale : δ*D=ρ/2 := by dsimp only [δ];field_simp [Dpos.ne']
  refine ⟨s,s+T,l-2*ρ,l+w+2*ρ,a/2,(h+T)/2,δ,sp,le_add_of_nonneg_right tp,time,?_,by linarith only [ap],by linarith only [hT],dp,?_⟩
  · intro i t ht x hx
    let r:=t-s
    have hr : r∈Icc (0:ℝ) T := ⟨sub_nonneg.mpr ht.1,by dsimp only [r];linarith only [ht.2]⟩
    have vl:=abs_le.mp (move v r hr left)
    have vr:=abs_le.mp (move (v+e) r hr right)
    have use:=space i r hr x ⟨by linarith only [vl.2,hx.1],by linarith only [vr.1,hx.2]⟩
    rwa [show s+r=t by dsimp only [r];ring] at use
  · rintro ⟨z,y⟩ ⟨hz,hy⟩
    let τ:=T-z
    have τ0 : 0<τ := by dsimp only [τ];linarith only [hz.2,hT]
    have τT : τ<T := by dsimp only [τ];linarith only [hz.1,ap]
    have hr : τ∈Icc (0:ℝ) T:=⟨τ0.le,τT.le⟩
    have vl:=abs_le.mp (move v τ hr left)
    have vr:=abs_le.mp (move (v+e) τ hr right)
    let W:=w+e*τ
    have Wp : 0<W:=width τ hr
    have eqR : l+v*τ+W=l+w+(v+e)*τ := by dsimp only [W];ring
    have Wle : W≤D := by dsimp only [D];linarith only [vl.1,vr.2,eqR]
    have cost := mul_le_mul_of_nonneg_left Wle dp.le
    rw [scale] at cost
    have bot:=mul_le_mul_of_nonneg_left hy.1 Wp.le
    have top:=mul_le_mul_of_nonneg_left hy.2 Wp.le
    change (s+T-z∈Ioo s (s+T)) ∧ l+v*τ+W*y∈Ioo (l-2*ρ) (l+w+2*ρ)
    constructor
    · exact ⟨by linarith only [hz.2,hT],by linarith only [hz.1,ap]⟩
    · exact ⟨by nlinarith only [vl.1,bot,cost,rp],by nlinarith only [vr.2,top,cost,rp,eqR]⟩
end KS.Stability