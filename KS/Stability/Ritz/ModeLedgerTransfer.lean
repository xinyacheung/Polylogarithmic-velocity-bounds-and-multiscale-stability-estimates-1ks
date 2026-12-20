import KS.Stability.Ritz.ModeLedgerNominal
import KS.Stability.Ritz.GridKernelError
import KS.Stability.Ritz.RankPerturbation

open Finset
namespace KS.Stability.RitzModeLedger

abbrev N := 4096
noncomputable def energy (f : ℕ → ℝ) : ℝ := ∑ i ∈ range N, (f i)^2
noncomputable def diag (w f : ℕ → ℝ) : ℝ := ∑ i ∈ range N, w i * (f i)^2
noncomputable def triangle (X Y Z f : ℕ → ℝ) : ℝ :=
  diag Z f + 2 * ∑ i ∈ range N, ∑ j ∈ range i,
    (X i + ((i:ℝ)/128 - ((j:ℝ)/128+1/256))*Y i)*f i*f j
noncomputable def line (b f : ℕ → ℝ) : ℝ := ∑ i ∈ range N, b i * f i

private theorem lin_bound (b f : ℕ → ℝ) (v : ℝ) (h : ∀ i<N, |b i| ≤ v) :
    |line b f| ≤ (64*v)*Real.sqrt (energy f) := by
  let A := ∑ i ∈ range N, |f i|
  have e0 : 0 ≤ energy f := sum_nonneg (fun _ _ => sq_nonneg _)
  have s0 : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  have cs : A^2 ≤ 4096 * energy f := by
    simpa [A,energy,N] using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun i => |f i|)
  have hh : A ≤ 64*Real.sqrt (energy f) := (sq_le_sq₀ s0 (by positivity)).mp
    (by nlinarith only [cs,Real.sq_sqrt e0])
  have vp := (abs_nonneg _).trans (h 0 (by decide))
  unfold line
  calc
    _ ≤ ∑ i ∈ range N, |b i * f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ range N, v * |f i| := sum_le_sum (fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (abs_nonneg _))
    _ = v*A := by rw [←mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh vp).trans_eq (by ring)

private theorem diag_bound (w f : ℕ → ℝ) (v : ℝ) (h : ∀ i<N, |w i| ≤ v) :
    |diag w f| ≤ v * energy f := by
  unfold diag energy
  rw [mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i hi => by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (f i))]
    exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi)) (sq_nonneg _)))

private theorem diag_sub (u v f : ℕ → ℝ) : diag (fun i => u i-v i) f = diag u f - diag v f := by
  simp [diag,sub_mul,sum_sub_distrib]
private theorem line_sub (u v f : ℕ → ℝ) : line (fun i => u i-v i) f = line u f - line v f := by
  simp [line,sub_mul,sum_sub_distrib]
private theorem triangle_sub (X Y Z U V W f : ℕ → ℝ) :
    triangle (fun i => X i-U i) (fun i => Y i-V i) (fun i => Z i-W i) f =
      triangle X Y Z f - triangle U V W f := by
  unfold triangle
  rw [diag_sub]
  have H (i j : ℕ) (g : ℝ) : (X i-U i+g*(Y i-V i))*f i*f j =
      (X i+g*Y i)*f i*f j-(U i+g*V i)*f i*f j := by ring
  simp only [H,sum_sub_distrib]
  ring

/-- All sample, weight and rank discrepancies are charged to the same arbitrary
vector on the original 4096 cells. The rank correction keeps its negative sign. -/
theorem finite_transfer (odd : Bool) (f X Y Z w b : ℕ → ℝ) (c : ℝ)
    (hx : ∀ i<N, |X i-ritzNominal (nominalRow odd i).x| ≤ 3/10^9)
    (hy : ∀ i<N, |Y i-ritzNominal (nominalRow odd i).y| ≤ 12/10^10)
    (hz : ∀ i<N, |Z i-ritzNominal (nominalRow odd i).z| ≤ 3/10^9)
    (hw : ∀ i<N, |w i-ritzNominal (nominalRow odd i).w| ≤ 5/10^9)
    (hb : ∀ i<N, |b i-ritzNominal (nominalRow odd i).b| ≤ 5/10^7)
    (cs : |c-affine odd| ≤ 2/10^7) (cp : 0.39 ≤ c) :
    -(0.00075:ℝ)*energy f ≤ (47/50)*diag w f + triangle X Y Z f - (line b f)^2/c := by
  let a := fun i => nominalRow odd i
  let x := fun i => ritzNominal (a i).x
  let y := fun i => ritzNominal (a i).y
  let z := fun i => ritzNominal (a i).z
  let v := fun i => ritzNominal (a i).w
  let q := fun i => ritzNominal (a i).b
  have pos : 0 ≤ (47/50)*diag v f+triangle x y z f-(line q f)^2/(affine odd) := by
    cases odd with
    | false => simpa [a,x,y,z,v,q,affine,nominalRow,triangle,diag,line,N,add_assoc] using RitzSector0.full_nominal_price f
    | true => simpa [a,x,y,z,v,q,affine,nominalRow,triangle,diag,line,N,add_assoc] using RitzSector1.full_nominal_price f
  have ke := ritz_grid_kernel_error _ _ _ f hx hy hz
  change |triangle (fun i => X i-x i) (fun i => Y i-y i) (fun i => Z i-z i) f| ≤ _ at ke
  rw [triangle_sub] at ke
  have we := diag_bound (fun i => w i-v i) f _ hw
  rw [diag_sub] at we
  have be := lin_bound (fun i => b i-q i) f _ hb
  rw [line_sub] at be
  have br := lin_bound q f (1/20) (fun i hi => (nominal_row_bounds odd ⟨i,hi⟩).1)
  have d0 : 0.39 ≤ affine odd := by
    cases odd <;> norm_num [affine,ritzNominal,ritzBase,RitzSector0.affine,RitzSector1.affine]
  have e0 : 0 ≤ energy f := sum_nonneg (fun _ _ => sq_nonneg _)
  have rk := shock_ritz_rank_perturbation (by norm_num : (0:ℝ)<0.39) cp
    (by linarith : 0<affine odd) (by norm_num) (by norm_num) (by norm_num)
    (Real.sqrt_nonneg _) be br cs
  rw [Real.sq_sqrt e0] at rk
  have dc : (64*(1/20:ℝ))^2*(2/10^7)/(0.39*affine odd) ≤ (64*(1/20:ℝ))^2*(2/10^7)/(0.39*0.39) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [d0])
  have rk' := rk.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl dc) e0)
  norm_num at rk' ke
  change _ ≤ _ * energy f at ke
  linarith only [pos,(abs_le.mp we).1,(abs_le.mp ke).1,(abs_le.mp rk').2,e0]

theorem numerical_margins {ρ δ ξ κ η : ℝ} (ritz : ρ≤47/50) (raw : δ≤0.005333)
    (cross0 : 0≤ξ) (cross : ξ≤1.6*0.005547) (comp : κ≤1.6^2*0.1) (num : η≤0.00075) :
    (0.03:ℝ)≤0.62*(1-ρ)-η-δ-4*ξ^2 ∧ (0.03:ℝ)≤0.62-κ-δ-1/4 := by
  have s := mul_nonneg (sub_nonneg.mpr cross) (show 0≤1.6*0.005547+ξ by linarith)
  constructor <;> nlinarith

end KS.Stability.RitzModeLedger