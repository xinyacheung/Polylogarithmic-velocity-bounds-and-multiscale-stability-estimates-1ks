import KS.Stability.Reverse.JointActualCellGlobalForm
import KS.Stability.Flanks.PhysicalPartition
open Set MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- Price the physical IMS form including its split pressure integral.
The signed full-density estimate itself gives pressure integrability. -/
theorem separated_scale_receiver_strong_macro_form {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {t l u base width : ℝ} (ht : 0<t)
    (hw : 0<width) (lu : l≤u) (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (Y b q : ℝ→ℝ) (cy : ContDiff ℝ 1 Y) (cb : ContDiff ℝ 2 b)
    (N : MemLp Y 2 volume) (N₂ : MemLp (deriv (deriv Y)) 2 volume)
    (support : tsupport Y⊆Icc l u) (off : ∀ x,x∉Ioo base (base+width) → Y x=0 ∧ deriv Y x=0)
    (ε μ debt : ℝ) (gp : 0≤ε) (dp : 0≤debt) :
    let a:=deriv b
    let C:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+a x
    let Z:=deriv (deriv Y)
    let S:=fun x=>(Z x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(Z x)^2
    let full:=fun x=>jointSpatialDensity (C x) (deriv C x) (2*q x) (Y x) (deriv Y x) (Z x)
    let geo:=fun x=>∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀:=fun x=>(j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let rem:=fun x=>full x+(geo x-G₀ x+Δ x/16)*(Y x)^2
    IntervalIntegrable rem volume l u →
    (∫ x in l..u,rem x)+(ε/2)*(∫ x in l..u,S x)+debt≤ -μ*(∫ x in l..u,(Y x)^2) →
    macroFlankForm C q Y+4*(ε/8)*(∫ x,(Z x)^2)≤ -μ*(∫ x,(Y x)^2) := by
  intro a C Z S full geo G₀ Δ rem ir budget
  obtain ⟨int,charge⟩:=reverse_joint_actual_cell_global_form j lu htI hθ Y b C (deriv C) (fun x=>2*q x)
    cy cb N N₂ support (ε/2) (-μ) debt (by positivity) dp ir budget
  let bare:=fun x=> -(Z x+(C x)^2*Y x)^2+(2*(C x*deriv Y x)+deriv C x*Y x)^2+(deriv Y x)^2-(C x*Y x)^2
  have supY : tsupport Y⊆Icc base (base+width):=
    closure_minimal (fun x hx=>by by_contra v;exact hx (off x (fun y=>v (mem_Icc_of_Ioo y))).1) isClosed_Icc
  have izb:=N₂.integrable_sq.intervalIntegrable (a:=base) (b:=base+width)
  obtain ⟨ib,_,_,_⟩:=reverse_joint_protected_cell_integrability j ht hw htI hθ buf Y b (fun _=>0) cy cb continuous_const off base (base+width) izb
  have eq₀ (x : ℝ) : jointSpatialDensity (C x) (deriv C x) 0 (Y x) (deriv Y x) (Z x)=bare x:=by dsimp only [jointSpatialDensity,bare];ring
  have it : IntervalIntegrable bare volume base (base+width):=ib.congr_uIoo (fun x _=>eq₀ x)
  have ibare : Integrable bare:=((intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hw.le)).1 it).integrable_of_forall_notMem_eq_zero (fun x hx=>by
    have ns : x∉tsupport Y:=fun h=>hx (supY h)
    have o:=off x (fun y=>hx (mem_Icc_of_Ioo y))
    have z : Z x=0:=deriv_of_notMem_tsupport (fun h=>ns (tsupport_deriv_subset h))
    simp [bare,o.1,o.2,z])
  let price:=fun x=>q x*(Y x)^2
  have eq (x : ℝ) : full x=bare x+price x:=by dsimp only [full,bare,price,jointSpatialDensity];ring
  have iprice : Integrable price:=(int.sub ibare).congr (.of_forall fun x=>by change full x-bare x=price x;rw [eq];ring)
  have form : macroFlankForm C q Y=∫ x,full x:=by
    change (∫ x,bare x)+(∫ x,price x)=_
    simp_rw [eq];exact (integral_add ibare iprice).symm
  rw [form,show 4*(ε/8)=ε/2 by ring]
  exact charge

end KS.Stability

