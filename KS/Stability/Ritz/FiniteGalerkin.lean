import KS.Stability.Ritz.ThreeChannels
open Finset
namespace KS.Stability
/-- The diagonal and the three lower-triangle channels of the actual
cell Galerkin form, with the affine trace already subtracted. -/
theorem ritz_galerkin_channels (N : ℕ) (X Y Z grid mid w b f : ℕ→ℝ) (c ρ : ℝ)
    (cp : 0<c) :
    let U:=fun i=> (![c*(X i+grid i*Y i),-(c*Y i),-b i] : RitzVec)
    let V:=fun i=> (![1,mid i,b i] : RitzVec)
    let d:=fun i=>c*(ρ*w i+Z i)-(b i)^2
    let m:=fun i k=>∑ j∈range i,f j*V j k
    (∑ i∈range N,(d i*(f i)^2+2*f i*ritzDot (U i) (m i)))=
      c*(ρ*(∑ i∈range N,w i*(f i)^2)+(∑ i∈range N,Z i*(f i)^2)+
        2*(∑ i∈range N,∑ j∈range i,(X i+(grid i-mid j)*Y i)*f i*f j)-
        (∑ i∈range N,b i*f i)^2/c) := by
  intro U V d m
  have rank (n : ℕ) : (∑ i∈range n,b i*f i)^2=
      (∑ i∈range n,(b i*f i)^2)+2*(∑ i∈range n,∑ j∈range i,(b i*f i)*(b j*f j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      rw [←mul_sum (range n) (fun j=>b j*f j) (b n*f n),add_sq,ih];ring
  have form (i : ℕ) : ritzDot (U i) (m i)=
      ∑ j∈range i,(c*(X i+(grid i-mid j)*Y i)-b i*b j)*f j := by
    simp only [ritzDot,m,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    simp [U,V,Fin.sum_univ_three];ring
  have raw : c*(ρ*(∑ i∈range N,w i*(f i)^2)+(∑ i∈range N,Z i*(f i)^2)+
        2*(∑ i∈range N,∑ j∈range i,(X i+(grid i-mid j)*Y i)*f i*f j)-
        (∑ i∈range N,b i*f i)^2/c)=
      c*ρ*(∑ i∈range N,w i*(f i)^2)+c*(∑ i∈range N,Z i*(f i)^2)+
      (2*c)*(∑ i∈range N,∑ j∈range i,(X i+(grid i-mid j)*Y i)*f i*f j)-
      (∑ i∈range N,b i*f i)^2 := by field_simp [cp.ne']
  rw [raw,rank]
  simp only [form,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  have E : (∑ j∈range i,2*f i*((c*(X i+(grid i-mid j)*Y i)-b i*b j)*f j))=
      (∑ j∈range i,2*c*((X i+(grid i-mid j)*Y i)*f i*f j))-
        2*(∑ j∈range i,(b i*f i)*(b j*f j)) := by
    simp only [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
  dsimp only [d];simp only [mul_sum] at E
  rw [E];ring

end KS.Stability
