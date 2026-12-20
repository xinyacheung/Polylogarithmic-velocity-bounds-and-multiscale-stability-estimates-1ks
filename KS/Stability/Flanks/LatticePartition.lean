import KS.Stability.Flanks.LatticeJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_lattice_partition :
    ∃ B : ℝ,1≤B ∧ ∀ (R : ℝ) (_rp : 0<R) (l r : ℝ),
    let I:=Finset.Icc (⌊l/R⌋-1) (⌊r/R⌋+1)
    let χ:=macroFlankLatticeHat R
    (∀ i∈I,ContDiff ℝ 2 (χ i) ∧ HasCompactSupport (χ i) ∧ ∀ x,χ i x≠0 → |x-i*R|<R) ∧
      ∀ x∈Icc l r,(∑ i∈I,(χ i x)^2)=1 ∧
      (∑ i∈I,(deriv (χ i) x)^2)≤3*(B/R)^2 ∧ (∑ i∈I,(deriv (deriv (χ i)) x)^2)≤3*(B/R^2)^2 := by
  obtain ⟨B,hB,jets⟩:=macro_flank_lattice_jets
  refine ⟨B,hB,?_⟩
  intro R rp l r I χ
  refine ⟨fun i _=>macro_flank_lattice_cutoff R rp i,?_⟩
  intro x hx
  let z : ℤ:=⌊x/R⌋
  have zl : ⌊l/R⌋≤z:=Int.floor_mono (div_le_div_of_nonneg_right hx.1 rp.le)
  have zu : z≤⌊r/R⌋:=Int.floor_mono (div_le_div_of_nonneg_right hx.2 rp.le)
  have low : (z:ℝ)≤x/R:=Int.floor_le _
  have top : x/R<(z:ℝ)+1:=Int.lt_floor_add_one _
  let J:=Finset.Icc (z-1) (z+1)
  have sub : J⊆I:=Finset.Icc_subset_Icc (by omega) (by omega)
  let pair : Finset ℤ:={z,z+1}
  have pairI : pair⊆I:=by
    intro i hi
    have H : i=z ∨ i=z+1:=by simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using hi
    rw [Finset.mem_Icc];omega
  have ident : (∑ i∈I,(χ i x)^2)=(∑ i∈pair,(χ i x)^2):=by
    symm
    apply Finset.sum_subset pairI
    intro i _ hi
    have h : i≠z ∧ i≠z+1:=by simpa [pair] using hi
    have side : i≤z-1 ∨ z+2≤ i:=by omega
    have off : χ i x=0:=by
      apply macro_cosine_hat_off
      rcases side with side|side
      · right
        have v : (i:ℝ)≤(z:ℝ)-1:=by exact_mod_cast side
        linarith only [v,low]
      · left
        have v : (z:ℝ)+2≤(i:ℝ):=by exact_mod_cast side
        linarith only [v,top]
    simp [off]
  have tiling : (∑ i∈I,(χ i x)^2)=1:=by
    rw [ident]
    simp only [pair,Finset.sum_insert (by simp : z∉({z+1}:Finset ℤ)),Finset.sum_singleton]
    have H:=macro_cosine_hat_pair (x:=x/R-z) ⟨by linarith only [low],by linarith only [top]⟩
    change (macroCosineHat (x/R-z))^2+(macroCosineHat (x/R-((z+1:ℤ):ℝ)))^2=1
    simpa only [Int.cast_add,Int.cast_one,sub_add_eq_sub_sub] using H
  have outside (i : ℤ) (hi : i∉J) : x/R-i∉Icc (-1:ℝ) 1:=by
    intro h
    apply hi
    rw [Finset.mem_Icc]
    constructor
    · by_contra! no
      have v : (i:ℝ)≤(z:ℝ)-2:=by exact_mod_cast (show i≤z-2 by omega)
      linarith only [v,low,h.2]
    · by_contra! no
      have v : (z:ℝ)+2≤(i:ℝ):=by exact_mod_cast (show z+2≤ i by omega)
      linarith only [v,top,h.1]
  have card : J.card=3:=by simp [J,Int.card_Icc]; omega
  have cost (f : ℤ→ℝ) (K : ℝ) (absBound : ∀ i,|f i|≤K) (zero : ∀ i∉J,f i=0) :
      (∑ i∈I,(f i)^2)≤3*K^2:=by
    have subeq : (∑ i∈J,(f i)^2)=(∑ i∈I,(f i)^2):=Finset.sum_subset sub (fun i _ hi=>by simp [zero i hi])
    rw [←subeq]
    calc
      _≤∑ _i∈J,K^2:=Finset.sum_le_sum (fun i _=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (absBound i) 2)
      _=3*K^2:=by simp [card]
  exact ⟨tiling,cost _ _ (fun i=>(jets R rp i x).1) (fun i hi=>((jets R rp i x).2.2 (outside i hi)).1),
    cost _ _ (fun i=>(jets R rp i x).2.1) (fun i hi=>((jets R rp i x).2.2 (outside i hi)).2)⟩

end KS.Stability
