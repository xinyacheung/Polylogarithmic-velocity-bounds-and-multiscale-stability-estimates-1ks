import KS.Stability.Reverse.GeometryReserves
import KS.Stability.Reverse.JointClampedMainSquares
open Set MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- Turn the true supported deep-cell result into the global signed form
and its cut curvature, as consumed by the one-sided IMS inequality. -/
theorem reverse_joint_actual_cell_global_form {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {t l u : ℝ} (lu : l≤u)
    (ht : ∀ i,t∈Icc (j i).a (j i).b) (θ : ∀ i,0≤(j i).θ)
    (Y b C A q : ℝ → ℝ) (cy : ContDiff ℝ 1 Y) (cb : ContDiff ℝ 2 b)
    (N : MemLp Y 2 volume) (N₂ : MemLp (deriv (deriv Y)) 2 volume) (support : tsupport Y⊆Icc l u)
    (γ r debt : ℝ) (gp : 0≤γ) (dp : 0≤debt) :
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let Z := deriv (deriv Y)
    let a := deriv b
    let S := fun x => (Z x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(Z x)^2
    let L := fun x => jointSpatialDensity (C x) (A x) (q x) (Y x) (deriv Y x) (Z x)
    let rem := fun x => L x+(G x-G₀ x+Δ x/16)*(Y x)^2
    IntervalIntegrable rem volume l u →
    (∫ x in l..u,rem x)+γ*(∫ x in l..u,S x)+debt≤r*(∫ x in l..u,(Y x)^2) →
    Integrable L ∧ (∫ x,L x)+γ*(∫ x,(Z x)^2)≤r*(∫ x,(Y x)^2) := by
  intro G G₀ Δ Z a S L rem ir budget
  obtain ⟨gI,g₀I,dI⟩ := reverse_material_slice_integrable j t (Fin.last n) ht Y N
  obtain ⟨gge,dge⟩ := reverse_geometry_reserves j (Fin.last n) t ht θ Y N
  let old := fun x => G x*(Y x)^2-G₀ x*(Y x)^2+(Δ x*(Y x)^2)/16
  have IO : Integrable old := (gI.sub g₀I).add (dI.div_const 16)
  have oldp : 0≤∫ x,old x := by
    have add : (∫ x,old x)=(∫ x,G x*(Y x)^2-G₀ x*(Y x)^2)+(∫ x,(Δ x*(Y x)^2)/16) := integral_add (gI.sub g₀I) (dI.div_const 16)
    have sub : (∫ x,G x*(Y x)^2-G₀ x*(Y x)^2)=(∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2) := integral_sub gI g₀I
    rw [add,sub,integral_div]
    exact add_nonneg gge (div_nonneg dge (by norm_num))
  have out (x : ℝ) (hx : x∉Icc l u) : Y x=0 ∧ deriv Y x=0 ∧ Z x=0 := by
    have ns : x∉tsupport Y := fun h => hx (support h)
    exact ⟨image_eq_zero_of_notMem_tsupport ns,deriv_of_notMem_tsupport ns,deriv_of_notMem_tsupport (fun h => ns (tsupport_deriv_subset h))⟩
  have rem0 (x : ℝ) (hx : x∉Icc l u) : rem x=0 := by
    obtain ⟨v,d,z⟩ := out x hx; simp [rem,L,jointSpatialDensity,v,d,z]
  have irem : Integrable rem := ((intervalIntegrable_iff_integrableOn_Icc_of_le lu).1 ir).integrable_of_forall_notMem_eq_zero rem0
  have eq (x : ℝ) : L x=rem x-old x := by dsimp only [rem,old];ring
  have iL : Integrable L := (irem.sub IO).congr (.of_forall fun x => (eq x).symm)
  have form : (∫ x,L x)≤∫ x,rem x := by simp_rw [eq];rw [integral_sub irem IO];linarith only [oldp]
  have loc (f : ℝ → ℝ) (h : ∀ x,x∉Icc l u → f x=0) : (∫ x in l..u,f x)=∫ x,f x := by
    rw [intervalIntegral.integral_of_le lu,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h
  have zi : IntervalIntegrable (fun x => (Z x)^2) volume l u := N₂.integrable_sq.intervalIntegrable
  have si : IntervalIntegrable S volume l u := (reverse_joint_clamped_main_squares Y b l u cy cb zi).add zi
  have sc : (∫ x in l..u,(Z x)^2)≤∫ x in l..u,S x := by
    apply intervalIntegral.integral_mono_on lu zi si
    intro x _;dsimp only [S];linarith only [sq_nonneg (Z x+(a x)^2*Y x),sq_nonneg (2*a x*deriv Y x+deriv a x*Y x)]
  rw [loc _ rem0,loc (fun x => (Y x)^2) (fun x hx => by rw [(out x hx).1];norm_num)] at budget
  rw [loc _ (fun x hx => by rw [(out x hx).2.2];norm_num)] at sc
  exact ⟨iL,by linarith only [dp,form,budget,mul_le_mul_of_nonneg_left sc gp]⟩
end KS.Stability


