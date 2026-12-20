import KS.Stability.Reverse.JointProtectedCellIntegrability
import KS.Stability.JointWalls.PressureSplit
open Set MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- Identify the whole signed density consumed by IMS with the two
physical spatial integrals in the reflected time-evolution identity. -/
theorem reverse_joint_canonical_full_density {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (Y b m : ℝ → ℝ) (cy : ContDiff ℝ 1 Y) (cb : ContDiff ℝ 2 b) (cm : Continuous m)
    (N : MemLp Y 2 volume) (N₂ : MemLp (deriv (deriv Y)) 2 volume)
    (off : ∀ x,x∉Ioo l (l+w) → Y x=0 ∧ deriv Y x=0) :
    let a := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let C := fun x => a x+deriv b x
    let Z := deriv (deriv Y)
    let q := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x
    let L := fun x => jointSpatialDensity (C x) (deriv C x) (2*q x) (Y x) (deriv Y x) (Z x)
    let bare := fun x => -(Z x+(C x)^2*Y x)^2+(2*C x*deriv Y x+deriv C x*Y x)^2+(deriv Y x)^2-(C x*Y x)^2
    let price := fun x => q x*(Y x)^2
    Integrable (fun x => (∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x))*(Y x)^2) →
    Integrable L ∧ (∫ x,L x)=(∫ x,bare x)+(∫ x,price x) := by
  intro a C Z q L bare price fi
  have lu : l≤l+w := le_add_of_nonneg_right hw.le
  let ext := Icc l (l+w)
  have supY : tsupport Y⊆Icc l (l+w) :=
    closure_minimal (fun x hx => by by_contra v;exact hx (off x (fun y => v (mem_Icc_of_Ioo y))).1) isClosed_Icc
  have iz := N₂.integrable_sq.intervalIntegrable (a:=l) (b:=l+w)
  obtain ⟨ib,_,_,_⟩ := reverse_joint_protected_cell_integrability j ht hw htI hθ buf Y b (fun _ => 0) cy cb continuous_const off l (l+w) iz
  have eq₀ (x : ℝ) : jointSpatialDensity (C x) (deriv C x) 0 (Y x) (deriv Y x) (Z x)=bare x := by dsimp only [jointSpatialDensity,bare];ring
  have it : IntervalIntegrable bare volume l (l+w) := ib.congr_uIoo (fun x _ => eq₀ x)
  have ibare : Integrable bare := ((intervalIntegrable_iff_integrableOn_Icc_of_le lu).1 it).integrable_of_forall_notMem_eq_zero (fun x hx => by
    have ns : x∉tsupport Y := fun h => hx (supY h)
    have o := off x (fun y => hx (mem_Icc_of_Ioo y))
    have z : Z x=0 := deriv_of_notMem_tsupport (fun h => ns (tsupport_deriv_subset h))
    simp [bare,o.1,o.2,z])
  obtain ⟨ip,_⟩ := joint_wall_pressure_split_of_integrable j t l w ht htI Y N (fun x hx => (off x hx).1) fi
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc l (l+w)) cm.continuousOn
  have im := (joint_wall_protected_moment N cm.measurable (fun x hx => (off x hx).1) (fun x hx => hB x (mem_Icc_of_Ioo hx))).1
  have iprice : Integrable price := (ip.add im).congr (.of_forall fun x => by change physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2+m x*(Y x)^2=(physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x)*(Y x)^2;ring)
  have eq (x : ℝ) : L x=bare x+price x := by dsimp only [L,bare,price,jointSpatialDensity];ring
  refine ⟨(ibare.add iprice).congr (.of_forall fun x => (eq x).symm),?_⟩
  simp_rw [eq];exact integral_add ibare iprice
end KS.Stability




