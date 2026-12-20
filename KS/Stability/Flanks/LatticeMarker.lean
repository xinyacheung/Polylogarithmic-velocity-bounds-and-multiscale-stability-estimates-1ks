import KS.Stability.Flanks.LatticeCutoff
import KS.Stability.SeparatedScales.ReceiverWeakWall
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A single spatial cutoff that meets the exceptional set has a unique coarse
marker position. Other labels at precisely the same position remain permitted. -/
theorem macro_flank_lattice_marker {l r R rad drift err : ℝ} (rp : 0<R) (span : R≤rad)
    (I : Finset ℤ) (m : ℕ) (Z : ℤ→ℝ) (strong : ℤ→Prop) (weak : ℝ→Prop)
    (data : ∀ x∈Icc l r,¬weak x → ∃ i∈I,i%(m:ℤ)=0 ∧ |Z i-(x-drift)|≤err ∧ strong i ∧
      ∀ k∈I,k%(m:ℤ)=0 → Z k=Z i ∨ 4*rad+2*err< |Z k-Z i|) (v : ℤ) :
    (∀ x∈Icc l r,macroFlankLatticeHat R v x≠0 → weak x) ∨
    ∃ i∈I,i%(m:ℤ)=0 ∧ strong i ∧
      (∀ k∈I,k%(m:ℤ)=0 → Z k=Z i ∨ 4*rad+2*err< |Z k-Z i|) ∧
      (∀ x∈Icc l r,macroFlankLatticeHat R v x≠0 → |Z i-(x-drift)|≤err+2*R) ∧
      (∀ x∈Icc l r,macroFlankLatticeHat R v x≠0 → ¬weak x → |Z i-(x-drift)|≤err) := by
  classical
  by_cases all : ∀ x∈Icc l r,macroFlankLatticeHat R v x≠0 → weak x
  · exact Or.inl all
  push Not at all
  obtain ⟨y,hy,cut,ny⟩:=all
  obtain ⟨i,im,modi,ey,si,sep⟩:=data y hy ny
  have loc:= (macro_flank_lattice_cutoff R rp v).2.2
  have dist (x : ℝ) (cx : macroFlankLatticeHat R v x≠0) : |y-x|≤2*R:=by
    have H:=abs_sub_le y (v*R) x
    rw [abs_sub_comm (v*R) x] at H
    linarith only [H,loc x cx,loc y cut]
  have near (x : ℝ) (cx : macroFlankLatticeHat R v x≠0) : |Z i-(x-drift)|≤err+2*R:=by
    have H:=abs_sub_le (Z i) (y-drift) (x-drift)
    rw [sub_sub_sub_cancel_right] at H
    linarith only [H,ey,dist x cx]
  refine Or.inr ⟨i,im,modi,si,sep,fun x _ hx=>near x hx,?_⟩
  intro x hx cx nw
  obtain ⟨k,km,modk,ek,_⟩:=data x hx nw
  rcases sep k km modk with same|apart
  · rwa [←same]
  · have H:=abs_sub_le (Z k) (x-drift) (Z i)
    rw [abs_sub_comm (x-drift) (Z i)] at H
    linarith only [H,ek,near x cx,apart,span,rp]
end KS.Stability

