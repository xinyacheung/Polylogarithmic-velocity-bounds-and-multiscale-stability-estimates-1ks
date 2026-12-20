import KS.Stability.SeparatedScales.ReceiverClock
import KS.Stability.DeepWings.ActualEncounterUnion
open Set MeasureTheory
namespace KS.Stability

/-- A fixed real multiple of the Galilean drift distance has one bad-time
set. Its finite covering multiplicity is chosen before the amplitude. -/
theorem separated_scale_receiver_wide_union (M : ℝ) (Mp : 0≤M) :
    ∃ n : ℕ,0<n ∧ ∀ {D F T a b c : ℝ},0<D → 0≤F → ∀ good : ℝ→ℝ→Prop,
    let μ:=(volume : Measure ℝ).restrict (Ioc a b)
    (∀ y : ℝ,∃ B : Set ℝ,MeasurableSet B ∧ ((n:ℝ)*F)*μ.real B≤T ∧
      ∀ u,u∉B → ∀ z,|z-y|≤D → good u z) →
    ∃ B : Set ℝ,MeasurableSet B ∧ F*μ.real B≤T ∧ ∀ u,u∉B → ∀ z,|z-c|≤M*D → good u z := by
  classical
  let N:=⌈M⌉
  let I:=Finset.Icc (-N-1) (N+1)
  have nM : M≤(N:ℝ):=Int.le_ceil M
  have n0 : 0≤N:=by exact_mod_cast Mp.trans nM
  have incl : (0:ℤ)∈I:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have card : 0<I.card:=Finset.card_pos.mpr ⟨0,incl⟩
  refine ⟨I.card,card,?_⟩
  intro D F T a b c Dp Fp good μ patch
  choose B bm cost outside using patch
  let E:=fun i : ℤ=>B (c+(i:ℝ)*D)
  let all:=⋃ i∈I,E i
  have am : MeasurableSet all:=Finset.measurableSet_biUnion I (fun i _=>bm _)
  let : IsFiniteMeasure μ := ⟨by dsimp only [μ];rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  have pay : (I.card:ℝ)*(F*μ.real all)≤(I.card:ℝ)*T := by
    calc
      _ = ((I.card:ℝ)*F)*μ.real all := by ring
      _ ≤ ((I.card:ℝ)*F)*∑ i∈I,μ.real (E i) := mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le I E) (by positivity)
      _ = ∑ i∈I,((I.card:ℝ)*F)*μ.real (E i) := Finset.mul_sum ..
      _ ≤ ∑ _i∈I,T := Finset.sum_le_sum (fun i _=>cost _)
      _ = _ := by simp
  refine ⟨all,am,(le_of_mul_le_mul_left pay (by exact_mod_cast card)),?_⟩
  intro u clean z near
  let v:=(z-c)/D
  let k:=⌊v⌋
  have close : -M≤v ∧ v≤M := ⟨(le_div_iff₀ Dp).mpr (by linarith only [(abs_le.mp near).1]),
    (div_le_iff₀ Dp).mpr (by linarith only [(abs_le.mp near).2])⟩
  have kl : (k:ℝ)≤v:=Int.floor_le v
  have ku : v<(k:ℝ)+1:=Int.lt_floor_add_one v
  have ki : k∈I := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show -(N:ℝ)-1≤(k:ℝ) by linarith only [close.1,ku,nM])
    · exact_mod_cast (show (k:ℝ)≤(N:ℝ)+1 by linarith only [close.2,kl,nM])
  have no : u∉E k:=fun he=>clean (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨ki,he⟩⟩)
  apply outside (c+(k:ℝ)*D) u no z
  have lower:=(le_div_iff₀ Dp).mp kl
  have upper:=(div_lt_iff₀ Dp).mp ku
  apply abs_le.mpr;constructor <;> nlinarith only [lower,upper,Dp]

end KS.Stability
