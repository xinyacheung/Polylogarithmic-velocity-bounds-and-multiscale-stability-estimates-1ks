import KS.Stability.Reverse.JointLocalIsolatedGridOn
import KS.Stability.Reverse.JointLocalParentHeight
import KS.Stability.Reverse.JointLocalPhysicalLongShort
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All terminal short minimizing feet on an isolated receiver strip of
the true Galilean flow, from a single protected physical parent. -/
theorem reverse_joint_local_physical_isolated_grid_on {κ j : ℝ} (hk : 0<κ)
    (h1 : κ≤1) (hj : (211/200:ℝ)*κ<j) :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s T a b L R o step : ℝ),
      0<T → 0<step → 0<s-h-4*r^4 → L≤R →
      a+(5*h+T)*M<L-M*T → R+M*T<b-(5*h+T)*M →
      (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      let δ := h*ρ
      let travel := (h+8*T)*ρ
      ∀ Z : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
          (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z i t-Z i u|≤M*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i)) →
        ∀ lo hi : ℝ, L≤lo-δ-M*T → hi+δ+M*T≤R →
        (∀ i : ℤ,o+i*step∈Icc L R → Z i T∉Icc (lo-δ-travel) (hi+δ+travel)) →
        ∀ x∈Icc lo hi,∀ y∈Icc lo hi,∀ v∈Icc a b,∀ w∈Icc a b,
        (∀ z∈Icc a b,shallowForesightAction (H T) h x v≤shallowForesightAction (H T) h x z) →
        (∀ z∈Icc a b,shallowForesightAction (H T) h y w≤shallowForesightAction (H T) h y z) →
        |(x-v)/h-(y-w)/h|≤max (step/T) ((hi-lo)/(h+T))+6*ρ := by
  obtain ⟨B,hB,source⟩ := reverse_joint_local_physical_long_short hk h1 hj
  refine ⟨B,hB,?_⟩
  filter_upwards [source,reverse_joint_local_short_foot_powers hk h1 hj] with V paid power
  intro r h M φ hφ p epoch s T a b L R o step Tp sp past LR low high cap H ρ δ travel
  obtain ⟨V1,me,_,hp,_,_,_,_⟩ := power
  change M=V at me
  change 0<h at hp
  have vp := zero_lt_one.trans_le V1
  have mp : 0≤M := me ▸ vp.le
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have small : r^2≤1 := pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num))
  have start : 0<s-4*r^4 := by linarith only [past,hp]
  have mt := mul_nonneg mp Tp.le
  have margin : 0≤(5*h+T)*M := mul_nonneg (by positivity) mp
  have ab : a≤b := by linarith only [LR,low,high,mt,margin]
  have belt : Icc (L-M*T) (R+M*T)⊆Icc a b := by
    apply Icc_subset_Icc <;> linarith only [low,high,margin]
  obtain ⟨hc,lip⟩ := reverse_joint_local_parent_height φ hφ p epoch rp small start
    (fun t ht z hz => cap t ⟨by linarith only [ht.1,hp],ht.2⟩ z hz)
  let E := B*V^(2-κ/500)
  have ep : 0<E := mul_pos (zero_lt_one.trans_le hB) (Real.rpow_pos_of_pos vp _)
  have rootp := Real.sqrt_pos.mpr (div_pos ep hp)
  apply reverse_joint_local_isolated_grid_on H ab hp Tp rootp sp mp belt hc lip
  intro t ht tp x hx
  have rt := mul_le_mul_of_nonneg_right ht.2 mp
  have inside : x∈Ioo (a+(5*h+t)*M) (b-(5*h+t)*M) := by
    constructor <;> nlinarith only [rt,low,high,hx.1,hx.2]
  have v := paid φ hφ p epoch s t a b x tp past inside (fun u hu z hz =>
    cap u ⟨hu.1,by linarith only [hu.2,ht.2]⟩ z hz)
  have eq : h*(Real.sqrt (E/h))^2=E := by rw [Real.sq_sqrt (div_pos ep hp).le]; field_simp
  rw [eq]
  simpa only [H,add_zero] using v

end KS.Stability


