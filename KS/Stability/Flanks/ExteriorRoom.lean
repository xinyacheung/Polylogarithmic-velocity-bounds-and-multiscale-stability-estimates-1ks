import KS.Stability.Flanks.LocalCoarseLabels
open Set
namespace KS.Stability

/-- An isolated local cluster whose representative visits the inner
receiver patch is isolated from every omitted coarse label for the whole
time interval. The tests and the grid bounds use the same fixed origin. -/
theorem macro_flank_exterior_room {V T C W c : ℝ} (V1 : 1≤V) (tp : 0<T)
    (cp : 0≤C) (width : W≤V*T) (m : ℕ) (ml : V^(1/24000:ℝ)/2≤(m:ℝ))
    (I : Finset ℤ) (Y : ℤ→ℝ→ℝ) :
    let step:=T*V^(1-1/12000:ℝ)
    let ds:=(m:ℝ)*step
    let J:=(Finset.Icc ⌈(c-(C+9)*(V*T))/ds⌉ ⌊(c+(C+9)*(V*T))/ds⌋).filter (fun k=>k*(m:ℤ)∈I)
    (∀ i∈I,Y i 0=(i:ℝ)*step ∧ ∀ u∈Icc 0 (2*T),|Y i u-Y i 0|≤V*u) →
    ∀ (i : ℤ),i∈I → ∀ t∈Icc 0 (2*T),|Y i t-c|≤C*(V*T) →
    (∀ j : ℤ,j*(m:ℤ)=i → j∈J) ∧
    ∀ (j : ℤ),j*(m:ℤ)∈I → j∉J → ∀ u∈Icc 0 (2*T),3*W < |Y (j*(m:ℤ)) u-Y i u| := by
  intro step ds J grid i ii t ht core
  obtain ⟨mem,_⟩:=macro_flank_local_coarse_labels V1 tp (show 0≤C+9 by linarith) m ml c I
  have v0:=zero_le_one.trans V1
  have pos:=mul_pos (zero_lt_one.trans_le V1) tp
  have disp (j : ℤ) (jj : j∈I) (u : ℝ) (hu : u∈Icc 0 (2*T)) : |Y j u-(j:ℝ)*step|≤2*(V*T):=by
    have H:=(grid j jj).2 u hu
    rw [(grid j jj).1] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hu.2 v0).trans_eq (by ring))
  have start : |(i:ℝ)*step-c|≤(C+2)*(V*T):=by
    have d:=disp i ii t ht
    rw [abs_sub_comm] at d
    linarith only [abs_sub_le ((i:ℝ)*step) (Y i t) c,d,core]
  constructor
  · intro j eq
    apply (mem j).mpr
    rw [eq]
    refine ⟨ii,?_⟩
    change |(i:ℝ)*step-c|≤(C+9)*(V*T)
    linarith only [start,pos]
  intro j jj out u hu
  have far : (C+9)*(V*T) < |((j*(m:ℤ):ℤ):ℝ)*step-c|:=lt_of_not_ge (fun near=>out ((mem _).mpr ⟨jj,near⟩))
  have d₁:=disp (j*(m:ℤ)) jj u hu
  have d₂:=disp i ii u hu
  rw [abs_sub_comm] at d₁
  linarith only [far,start,d₁,d₂,width,
    abs_sub_le (((j*(m:ℤ):ℤ):ℝ)*step) (Y (j*(m:ℤ)) u) c,
    abs_sub_le (Y (j*(m:ℤ)) u) (Y i u) c,abs_sub_le (Y i u) ((i:ℝ)*step) c]
end KS.Stability
