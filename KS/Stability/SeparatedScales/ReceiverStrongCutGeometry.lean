import KS.Stability.Flanks.LatticeCutoff
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Use one lattice cutoff on the union of its support and its registered
logarithmic core. No cutoff is introduced at the core ends. -/
theorem separated_scale_receiver_strong_cut_geometry {M D R z width ξ H k : ℝ} (m6 : 6≤M)
    (D1 : 1≤D) (rp : 0<R) (r1 : R≤1) (_w0 : 0≤width) (w1 : width≤M) (_kp : 0<k)
    (core : 0≤H ∧ H/k≤M) (i : ℤ)
    (near : |ξ-(i:ℝ)*R|≤M)
    (active : ∃ x∈Icc z (z+width),macroFlankLatticeHat R i x≠0) :
    let a:=(i:ℝ)*R
    let l:=min (a-2*R) (ξ-H/k)
    let u:=max (a+2*R) (ξ+H/k)
    let χ:=macroFlankLatticeHat R i
    l≤ξ-H/k ∧ ξ+H/k≤u ∧
    (∀ x∈Icc l u,|x-z|≤M^D*M) ∧
    (∀ x,x=l ∨ x=u → χ x=0 ∧ deriv χ x=0) ∧
    ∀ f : ℝ→ℝ,tsupport (fun x=>χ x*f x)⊆Icc l u := by
  intro a l u χ
  obtain ⟨_,_,loc⟩:=macro_flank_lattice_cutoff R rp i
  have supχ : tsupport χ⊆Icc (a-R) (a+R):=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have q:=abs_lt.mp (loc x hx)
    exact ⟨by linarith only [q.1],by linarith only [q.2]⟩
  have lp : l<a-R:=lt_of_le_of_lt (min_le_left ..) (by linarith only [rp])
  have up : a+R<u:=lt_of_lt_of_le (by linarith only [rp] : a+R<a+2*R) (le_max_left ..)
  obtain ⟨x₀,xz,hit⟩:=active
  have reach:=abs_lt.mp (loc x₀ hit)
  change -(R)<x₀-a ∧ x₀-a<R at reach
  have fw:=abs_le.mp near
  change -M≤ξ-a ∧ ξ-a≤M at fw
  have m1 : 1≤M:=by linarith only [m6]
  have sq : M*M≤M^D*M:=mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le m1 D1) (zero_le_one.trans m1)
  have size : 4*M≤M^D*M:=le_trans (mul_le_mul_of_nonneg_right (by linarith only [m6] : 4≤M) (zero_le_one.trans m1)) sq
  refine ⟨min_le_right ..,le_max_right ..,?_,?_,?_⟩
  · intro x xx
    have ll : z-4*M≤l:=le_min (by linarith only [xz.1,reach.2,r1,m6]) (by linarith only [xz.1,reach.2,fw.1,core.2,r1,m6])
    have uu : u≤z+4*M:=max_le (by linarith only [xz.2,reach.1,w1,r1,m6]) (by linarith only [xz.2,reach.1,w1,fw.2,core.2,r1,m6])
    exact (abs_le.mpr ⟨by linarith only [ll,xx.1],by linarith only [uu,xx.2]⟩).trans size
  · intro x hx
    have ns : x∉tsupport χ:=by
      intro h;obtain ⟨lower,upper⟩:=supχ h
      rcases hx with rfl|rfl
      · exact lp.not_ge lower
      · exact up.not_ge upper
    exact ⟨image_eq_zero_of_notMem_tsupport ns,deriv_of_notMem_tsupport ns⟩
  · intro f
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have h : χ x≠0:=by intro h;exact hx (by simp [h])
    exact Icc_subset_Icc lp.le up.le (supχ (subset_tsupport χ h))

end KS.Stability
