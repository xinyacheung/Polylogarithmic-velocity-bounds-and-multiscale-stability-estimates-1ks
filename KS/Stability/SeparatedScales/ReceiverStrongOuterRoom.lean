import KS.Stability.Flanks.ReceiverBadPrices
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The fitted R-box may cross the physical test wall. The larger real
parent foot buffer supplies both flank caps and all natural velocity jets
on that complete box and its two sampling supports. -/
theorem separated_scale_receiver_strong_outer_room :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {V D α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α),1≤V → 0≤D → ∀ {t X : ℝ},
    t∈Icc p.start p.finish → |X-p.center t|≤3*p.width → ∀ {l u r : ℝ},
    0<r → r≤1 → (∀ x∈Icc l u,|x-X|≤V^D*V) →
    let U:=physicalKSHeightSlope φ hφ t
    (∀ x∈Icc l u,|U x-p.layer.speed|≤V) ∧
    (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-p.layer.speed|≤V) ∧
    (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-p.layer.speed|≤V) ∧
    (∀ x∈Icc l u,∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤B*V^(1+(i:ℝ)/3)) := by
  obtain ⟨B,bp,jets⟩:=physicalKS_four_local_jets_of_amplitude_protected_past
  refine ⟨B,bp,?_⟩
  intro φ hφ V D α p V1 d0 t X ht hx l u r rp r1 loc U
  have room : 1≤V^D*V:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow V1 d0) V1
  have w0 : 0≤p.width:=by linarith only [hx,abs_nonneg (X-p.center t)]
  have past (x : ℝ) (xx : x∈Icc l u) (y : ℝ) (xy : |y-x|≤2*r) := p.foot t ht y (by
    linarith only [abs_sub_le y x (p.center t),abs_sub_le x X (p.center t),xy,loc x xx,hx,w0,room,r1])
  have cap (x : ℝ) (xx : x∈Icc l u) (y : ℝ) (xy : |y-x|≤2*r) : |U y-p.layer.speed|≤V:=by
    have H:=(past x xx y xy).2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa only [mul_zero,add_zero] using H
  have self (x : ℝ) : |x-x|≤2*r:=by rw [sub_self,abs_zero];positivity
  have wings (v : ℝ) (vr : |v|=r) (x : ℝ) (xx : x∈Icc l u) (y : ℝ) (hy : v⁻¹*(x-y)∈Icc (1:ℝ) 2) : |U y-p.layer.speed|≤V := by
    apply cap x xx y
    have vn : v≠0:=by intro vz;rw [vz,abs_zero] at vr;exact rp.ne' vr.symm
    have h : |v⁻¹*(x-y)|≤2:=by rw [abs_of_pos (zero_lt_one.trans_le hy.1)];exact hy.2
    have q:=mul_le_mul_of_nonneg_left h (abs_nonneg v)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ vn,one_mul,vr,abs_sub_comm,mul_comm r] at q
  refine ⟨fun x xx=>cap x xx x (self x),wings r (abs_of_pos rp),wings (-r) (by rw [abs_neg,abs_of_pos rp]),?_⟩
  intro x xx i i1 i4
  have H:=past x xx x (self x)
  exact jets φ hφ p.layer.speed t x V V1 H.2.1 H.2.2 i ⟨i1,i4⟩

end KS.Stability
