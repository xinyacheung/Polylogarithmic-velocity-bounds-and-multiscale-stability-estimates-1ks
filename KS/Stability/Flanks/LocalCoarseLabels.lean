import KS.Stability.DeepWings.ActualFineGridRange
open Set
namespace KS.Stability

/-- Count coarse labels whose initial positions can reach the travelling
receiver patch. The fine grid itself may be arbitrarily large. -/
theorem macro_flank_local_coarse_labels {V T C : ℝ} (V1 : 1≤V) (tp : 0<T)
    (cp : 0≤C) (m : ℕ) (ml : V^(1/24000:ℝ)/2≤(m:ℝ)) (c : ℝ) (I : Finset ℤ) :
    let step:=T*V^(1-1/12000:ℝ)
    let w:=C*(V*T)
    let ds:=(m:ℝ)*step
    let J:=(Finset.Icc ⌈(c-w)/ds⌉ ⌊(c+w)/ds⌋).filter (fun j=>j*(m:ℤ)∈I)
    (∀ j : ℤ,j∈J ↔ j*(m:ℤ)∈I ∧ |((j*(m:ℤ):ℤ):ℝ)*step-c|≤w) ∧
      (J.card:ℝ)≤1+4*C*V^(1/24000:ℝ) := by
  intro step w ds J
  have vp:=zero_lt_one.trans_le V1
  have q:=Real.rpow_pos_of_pos vp (1/24000:ℝ)
  have mp : 0<(m:ℝ):=by linarith only [q,ml]
  have dp : 0<ds:=by dsimp only [ds,step];positivity
  have wp : 0≤w:=by dsimp only [w];positivity
  obtain ⟨eq,cap⟩:=actual_deep_wing_fine_grid_range (o:=0) dp (show c-w≤c+w by linarith)
  simp only [sub_zero,zero_add] at eq cap
  constructor
  · intro j
    rw [Finset.mem_filter,eq j,abs_le]
    push_cast
    dsimp only [ds]
    constructor
    · rintro ⟨⟨a,b⟩,i⟩;exact ⟨i,by linarith only [a],by linarith only [b]⟩
    · rintro ⟨i,a,b⟩;exact ⟨⟨by linarith only [a],by linarith only [b]⟩,i⟩
  · have card : J.card≤(Finset.Icc ⌈(c-w)/ds⌉ ⌊(c+w)/ds⌋).card:=Finset.card_filter_le ..
    have loss : (c+w-(c-w))/ds≤4*C*V^(1/24000:ℝ):=by
      apply (div_le_iff₀ dp).mpr
      have exp : V^(1/24000:ℝ)*V^(1/24000:ℝ)*V^(1-1/12000:ℝ)=V:=by
        rw [←Real.rpow_add vp,←Real.rpow_add vp];norm_num
      have pos : 0≤4*C*V^(1/24000:ℝ)*(T*V^(1-1/12000:ℝ)):=by positivity
      have bound:=mul_le_mul_of_nonneg_right ml pos
      dsimp only [w,ds,step]
      linarith only [bound,congrArg (fun y=>2*C*T*y) exp]
    exact (show (J.card:ℝ)≤_ by exact_mod_cast card).trans (cap.trans (by linarith only [loss]))
end KS.Stability
