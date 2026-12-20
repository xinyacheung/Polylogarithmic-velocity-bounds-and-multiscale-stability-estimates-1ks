import KS.Stability.Clamped.ReversePhysicalReturn
import KS.Stability.Clamped.ReverseReceiverNormalization
import KS.Stability.Estimates.ShellTimeJets

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def normalizedAffineTilt (β offset : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => β*y-offset,by fun_prop⟩

theorem normalized_affine_multiplier (β offset : ℝ) (p : CellL2) :
    cellMulC ⟨fun y => Real.exp (normalizedAffineTilt β offset y),
      Real.continuous_exp.comp (normalizedAffineTilt β offset).continuous⟩ p=
      Real.exp (-offset) • cellExp β p := by
  have h : (⟨fun y => Real.exp (normalizedAffineTilt β offset y),
      Real.continuous_exp.comp (normalizedAffineTilt β offset).continuous⟩ : C(ℝ,ℝ))=
        Real.exp (-offset) • cellExpC β := by
    ext y
    change Real.exp (β*y-offset)=Real.exp (-offset)*Real.exp (β*y)
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h,mulC_smul]
  rfl

/-- Pure square bookkeeping: both tilts and all three jet slots are retained. -/
theorem normalized_mother_square (β o₁ o₂ d k : ℝ) (p dp z : CellL2) :
    let L := normalizedAffineTilt β o₁
    let R := normalizedAffineTilt (-β) o₂
    let C := fun b o => d⁻¹^4*‖Real.exp (-o) • cellExp b z‖^2+
      d⁻¹^2*‖Real.exp (-o) • cellExp b dp‖^2+
      k^4*‖Real.exp (-o) • cellExp b p‖^2
    (motherJetNorm L R d k p dp z)^2≤6*(C β o₁+C (-β) o₂) := by
  intro L R C
  let a := ‖Real.exp (-o₁) • cellExp β p‖
  let b := ‖Real.exp (-o₁) • cellExp β dp‖/d
  let c := ‖Real.exp (-o₁) • cellExp β z‖/d^2
  let a' := ‖Real.exp (-o₂) • cellExp (-β) p‖
  let b' := ‖Real.exp (-o₂) • cellExp (-β) dp‖/d
  let c' := ‖Real.exp (-o₂) • cellExp (-β) z‖/d^2
  have hnorm : motherJetNorm L R d k p dp z=(k^2*a+b+c)+(k^2*a'+b'+c') := by
    dsimp only [motherJetNorm,twoTiltNorm,L,R]
    simp only [normalized_affine_multiplier]
    dsimp only [a,b,c,a',b',c']
    ring
  have hC : C β o₁=c^2+b^2+(k^2*a)^2 := by
    dsimp only [C,a,b,c]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hC' : C (-β) o₂=c'^2+b'^2+(k^2*a')^2 := by
    dsimp only [C,a',b',c']
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [hnorm,hC,hC']
  have h₁ : (k^2*a+b+c)^2≤3*((k^2*a)^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (k^2*a-b),sq_nonneg (b-c),sq_nonneg (k^2*a-c)]
  have h₂ : (k^2*a'+b'+c')^2≤3*((k^2*a')^2+b'^2+c'^2) := by
    nlinarith only [sq_nonneg (k^2*a'-b'),sq_nonneg (b'-c'),sq_nonneg (k^2*a'-c')]
  nlinarith only [h₁,h₂,sq_nonneg ((k^2*a+b+c)-(k^2*a'+b'+c'))]

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- Full physical-time mother jet bound with the EXACT two terminal weights.
No additional factor T occurs, including the zero-length window. -/
theorem reverse_mother_jet_square_exact (hs : 0<s) (hd : 0<d)
    (β o₁ o₂ k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let Z₀ := timeReflection T.val (timeExtend W.ageCurvature)
    let L := normalizedAffineTilt β o₁
    let R := normalizedAffineTilt (-β) o₂
    (∫ r,(motherJetNorm L R d k (W.physicalPath (θ r))
      (cellVolterra (Z₀ r)) (Z₀ r))^2 ∂timeMeasure T)≤
      78*(‖Real.exp (-o₁) • cellExp β f‖^2+
        ‖Real.exp (-o₂) • cellExp (-β) f‖^2)*Real.exp ((128*k^4+k^4)*T.val) := by
  intro θ Z₀ L R
  let p := fun r => W.physicalPath (θ r)
  let dp := fun r => cellVolterra (Z₀ r)
  let C := fun b o r => d⁻¹^4*‖Real.exp (-o) • cellExp b (Z₀ r)‖^2+
    d⁻¹^2*‖Real.exp (-o) • cellExp b (dp r)‖^2+
    k^4*‖Real.exp (-o) • cellExp b (p r)‖^2
  have hp := reverse_physical_path_memLp W
  have hz := reverse_physical_curvature_memLp W
  have hdp := time_volterra_memLp _ hz
  have iC (b o : ℝ) : Integrable (C b o) (timeMeasure T) := by
    have a := (hz.continuousLinearMap_comp (cellExp b)).const_smul (Real.exp (-o))
    have b' := (hdp.continuousLinearMap_comp (cellExp b)).const_smul (Real.exp (-o))
    have c := (hp.continuousLinearMap_comp (cellExp b)).const_smul (Real.exp (-o))
    exact ((a.norm.integrable_sq.const_mul (d⁻¹^4)).add
      (b'.norm.integrable_sq.const_mul (d⁻¹^2))).add (c.norm.integrable_sq.const_mul (k^4))
  have iY := (mother_jet_norm_memLp L R d k p dp Z₀ hp hdp hz).norm.integrable_sq
  have iY' : Integrable (fun r => (motherJetNorm L R d k (p r) (dp r) (Z₀ r))^2)
      (timeMeasure T) := by
    simpa only [Real.norm_eq_abs,sq_abs] using iY
  have hi := integral_mono_ae iY' (((iC β o₁).add (iC (-β) o₂)).const_mul 6)
    (Eventually.of_forall (fun r => normalized_mother_square β o₁ o₂ d k (p r) (dp r) (Z₀ r)))
  simp only [Pi.add_apply,integral_const_mul] at hi
  rw [integral_add (iC β o₁) (iC (-β) o₂)] at hi
  have h₁ := reverse_normalized_physical_return W hs hd β o₁ k hk hβ hU
  have h₂ := reverse_normalized_physical_return W hs hd (-β) o₂ k hk
    (by simpa only [abs_neg] using hβ) hU
  change (∫ r,C β o₁ r ∂timeMeasure T)≤_ at h₁
  change (∫ r,C (-β) o₂ r ∂timeMeasure T)≤_ at h₂
  change (∫ r,(motherJetNorm L R d k (p r) (dp r) (Z₀ r))^2 ∂timeMeasure T)≤_
  nlinarith only [hi,h₁,h₂]

/-- Exact terminal datum of this reverse solution is the true receiver
transfer. Its support-normalized two tilts cost two copies of ||g||^2. -/
theorem reverse_receiver_mother_jet_square (hs : 0<s) (hd : 0<d)
    (κ lo hi k : ℝ) (hκ : 0≤κ) (hk : 1≤k) (hκk : |κ|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (D : NestedWallFamily T) (I : Set ℝ) (g : CellL2)
    (hf : f=D.forward ⟨T.val,⟨T.property,le_rfl⟩⟩ g)
    (hsupp : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (hcap : ∀ z ∈ I,
      let t : TimeInterval T := ⟨T.val,⟨T.property,le_rfl⟩⟩
      lo≤(D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t ∧
      (D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t≤hi) :
    let θ := projIcc 0 T.val T.property
    let Z₀ := timeReflection T.val (timeExtend W.ageCurvature)
    let L := normalizedAffineTilt κ (κ*hi)
    let R := normalizedAffineTilt (-κ) (-κ*lo)
    (∫ r,(motherJetNorm L R d k (W.physicalPath (θ r))
      (cellVolterra (Z₀ r)) (Z₀ r))^2 ∂timeMeasure T)≤
      156*‖g‖^2*Real.exp ((128*k^4+k^4)*T.val) := by
  intro θ Z₀ L R
  have H := reverse_mother_jet_square_exact W hs hd κ (κ*hi) (-κ*lo) k hk hκk hU
  have Hrec := (receiver_two_normalized_exp D ⟨T.val,⟨T.property,le_rfl⟩⟩
    κ lo hi hκ I g hsupp hcap).2.2
  rw [← hf] at Hrec
  have Hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hrec (by norm_num : (0:ℝ)≤78))
    (Real.exp_pos ((128*k^4+k^4)*T.val)).le
  exact H.trans (by nlinarith only [Hb])

end KS.Stability

