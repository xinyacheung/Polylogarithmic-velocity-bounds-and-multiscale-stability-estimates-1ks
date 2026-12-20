import KS.Stability.JointWalls.ProtectedCurvature
import KS.Stability.JointWalls.TiltedMaterialReserve
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Works on every protected mother or child, including the shallow part.
The ancestor count does not enter the coefficient of the physical time price. -/
theorem joint_wall_protected_shell_coefficient {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w β : ℝ),
      let V := scaleAmplitude V₀ g n
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p,ProtectedActualFootPast φ hφ p t x V) →
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      (∀ x∈Ioo l (l+w),|deriv (physicalKSHeightSlope φ hφ t) x|≤C*V^(4/3:ℝ)) ∧
        ∀ᵐ x ∂volume,x∈Ioo l (l+w) →
          513*(A x)^4+34*(deriv A x)^2≤Δ x/8+C*V^(4/3:ℝ)+4104*β^4 := by
  obtain ⟨Q,hQ,Jet⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,Mat⟩ := joint_wall_tilted_material_reserve ha hg
  obtain ⟨m',hm',Small⟩ := stopped_deep_curvature_budget ha hg
  let C := 34*(Q+1)^2
  have Qbig : Q≤C := by dsimp [C]; nlinarith only [hQ,sq_nonneg Q]
  refine ⟨C,max m m',hQ.trans Qbig,hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j t l w β V ht hw h0 hv θ amp times buf ages past A Δ
  have hmV : m≤V := (le_max_left ..).trans hv
  have mmV : m'≤V := (le_max_right ..).trans hv
  have v1 : 1≤V := hm.le.trans hmV
  have vn : 0<V := zero_lt_one.trans_le v1
  have H (x : ℝ) (hx : x∈Ioo l (l+w)) : |deriv (physicalKSHeightSlope φ hφ t) x|≤Q*V^(4/3:ℝ) := by
    obtain ⟨p,hV1,hPast,hAmp⟩ := past x hx
    simpa only [iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] using
      Jet φ hφ p t x V hV1 hPast hAmp 1 (by norm_num)
  refine ⟨fun x hx => (H x hx).trans (mul_le_mul_of_nonneg_right Qbig (Real.rpow_nonneg vn.le _)),?_⟩
  have hp := scaleAmplitude_prefix_ge h0 hg hmV
  have wpos (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [θ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (hp i.val (Nat.le_of_lt_succ i.isLt))) _
  have P := joint_wall_protected_curvature φ hφ j a V Q t 0 0 l (l+w) (zero_le_one.trans hQ) v1
    (le_add_of_nonneg_right hw.le) ht times buf wpos ages (Small V₀ n φ hφ j h0 mmV θ amp).1
    (by simpa only [zero_mul,add_zero] using H)
  filter_upwards [P] with x hx wall
  let A₀ := deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t)
  have mat := (Mat V₀ n φ hφ j t l w x β h0 hmV θ amp ht times buf (mem_Icc_of_Ioo wall)).2
  have curv := hx wall
  change 34*(deriv A₀ x)^2≤C*V^(4/3-2*a) at curv
  have large := Real.rpow_le_rpow_of_exponent_le v1 (show 4/3-2*a≤(4/3:ℝ) by linarith only [ha])
  have cpos : 0≤C := (zero_le_one.trans hQ).trans Qbig
  change 513*(A₀ x+β)^4+34*(deriv (fun ξ => A₀ ξ+β) x)^2≤_
  rw [deriv_add_const]
  change 513*(A₀ x+β)^4≤Δ x/8+4104*β^4 at mat
  linarith only [mat,curv,mul_le_mul_of_nonneg_left large cpos]
end KS.Stability