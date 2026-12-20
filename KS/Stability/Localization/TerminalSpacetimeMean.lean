import KS.Stability.Localization.TerminalTraceTransfer
open Set MeasureTheory
namespace KS.Stability
/-- Full terminal energy is paid from the spacetime mean on the same
short final slab. This estimate passes to a strong spacetime limit even
when no terminal representative of the approximations converges strongly. -/
theorem local_terminal_spacetime_mean (J : ℕ → ℝ → ℝ → ℝ) (ν η a b H C : ℝ)
    (ab : a<b) (nv : 0<ν) (n1 : ν≤1) (ep : 0≤η) (budget : η^2≤H*ν) (cp : 0≤C)
    (ck : ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |finiteHLEnergyCutoff i y|≤C)
    (cj : ∀ i≤4,ContinuousOn (Function.uncurry (J i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (dx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (J i t) (J (i+1) t y) y)
    (dt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => J 0 z y)
      (-(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y) t) :
    let K := finiteHLEnergyCutoff
    let u := J 0
    let e := fun t => ∫ y in (-1:ℝ)..1,K 0 y*(u t y)^2/2
    let M := ∫ t in a..b,∫ y in (-1:ℝ)..1,(u t y)^2
    let N := ∫ t in a..b,∫ y in (-1:ℝ)..1,|u t y|^3
    e b≤(∫ t in a..b,e t)/(b-a)+(9216+H+C/2)*M+(C/3)*N := by
  intro K u e M N
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  have lr : (-1:ℝ)≤1 := by norm_num
  have cU : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) S := cj 0 (by decide)
  have cK : ContinuousOn (fun z : ℝ × ℝ => K 0 z.2) S :=
    ((finite_HL_energy_cutoff_cont 0).comp continuous_snd).continuousOn
  have I (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) S) :
      IntervalIntegrable (fun t => ∫ y in (-1:ℝ)..1,f t y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab.le]
    simp only [intervalIntegral.integral_of_le lr]
    exact (finite_HL_rectangle_integrals ab.le lr f cf).1.integral_prod_left
  let m := fun t => ∫ y in (-1:ℝ)..1,(u t y)^2
  let n := fun t => ∫ y in (-1:ℝ)..1,|u t y|^3
  have Im := I (fun t y => (u t y)^2) (by apply (cU.pow (2 : ℕ)).congr; rintro ⟨t,y⟩ _; rfl)
  have In := I (fun t y => |u t y|^3) (by apply (cU.abs.pow (3 : ℕ)).congr; rintro ⟨t,y⟩ _; rfl)
  have Ie := I (fun t y => K 0 y*(u t y)^2/2) (by simpa only [Function.uncurry_def, Pi.pow_apply, Pi.mul_apply] using ((cK.mul (cU.pow (2 : ℕ))).div_const 2))
  have Hpos : 0≤H := nonneg_of_mul_nonneg_left ((sq_nonneg η).trans budget) nv
  let Z := (9216+H+C/2)*M+(C/3)*N
  have H₀ (s : ℝ) (hs : s∈Icc a b) : e b≤e s+Z := by
    have sub : Icc s b⊆Icc a b := Icc_subset_Icc hs.1 le_rfl
    have bound := local_terminal_trace_transfer J ν η s b H C hs.2 nv n1 ep budget cp ck
      (fun i hi => (cj i hi).mono (prod_mono sub (Subset.rfl))) (fun i hi t ht => dx i hi t (sub ht))
      (fun t ht => dt t (sub ht))
    have grow (f : ℝ → ℝ) (p : ∀ t,0≤f t) (hi : IntervalIntegrable f volume a b) :=
      intervalIntegral.integral_mono_interval (μ:=volume) (f:=f) hs.1 hs.2 le_rfl (Filter.Eventually.of_forall p) hi
    have hm := grow m (fun t => intervalIntegral.integral_nonneg lr (fun _ _ => sq_nonneg _)) Im
    have hn := grow n (fun t => intervalIntegral.integral_nonneg lr (fun _ _ => pow_nonneg (abs_nonneg _) _)) In
    change e b≤e s+(9216+H+C/2)*(∫ t in s..b,m t)+(C/3)*(∫ t in s..b,n t) at bound
    dsimp only [Z]
    linarith only [bound,mul_le_mul_of_nonneg_left hm (show 0≤9216+H+C/2 by positivity),
      mul_le_mul_of_nonneg_left hn (show 0≤C/3 by positivity)]
  have L := intervalIntegral.integral_mono_on (μ:=volume) ab.le (f:=fun _ => e b-Z) (g:=e)
    intervalIntegrable_const Ie (fun s hs => by linarith only [H₀ s hs])
  rw [intervalIntegral.integral_const,smul_eq_mul] at L
  have X : e b-Z≤(∫ t in a..b,e t)/(b-a) := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith only [L])
  dsimp only [Z] at X; linarith only [X]

end KS.Stability

