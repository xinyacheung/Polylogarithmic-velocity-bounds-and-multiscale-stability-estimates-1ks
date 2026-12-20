import KS.Stability.SeparatedScales.ReceiverShallowData
import KS.Stability.SeparatedScales.ReceiverWeakFlank
import KS.Stability.SeparatedScales.ReceiverWeakPowers
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At every genuinely shallow short-age point the complete physical
two-flank error is below a fixed share of the depth reserve. -/
theorem separated_scale_receiver_shallow_weighted {c δ : ℝ} (weak : c≤1/1000000000)
    (gain : (3/10000000000+2/10000000000:ℝ)<4*c/3)
    (sample : c/3<δ) (radius : δ≤1/3) : ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^(3/4:ℝ)
    let M := (r^3)⁻¹
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a t l u f : ℝ),
      a≤t-h → 0<a-4*r^4 → f∈Ioo (l+4*h*M) (u-4*h*M) →
      (∀ s∈Icc (a-4*r^4) t,∀ z∈Icc (l-8*r) (u+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch t
      H f-twoFootEnvelopeIn H h l u f≤h*M^2*V^(-(1/1000000:ℝ)) →
      let X:=f+p*(t-epoch)
      let R:=V^(-1/3+δ)
      let K:=V^(1-c)
      ∀ hr : 0<R,
      let q:=physicalTwoFlankWeight φ hφ R hr K (31/25) (5/4)
      let U:=physicalKSHeightSlope φ hφ t
      let g:=deriv (fun y=> -(Real.log (q t y))/2)
      let loss : ℝ:=3/10000000000+2/10000000000
      146*(g X)^4+36*(deriv g X)^2≤V^(4/3-loss)/65536 ∧
        72*(g X)^2≤V^(2/3-loss/2)/65536 ∧
        |deriv U X/2+(deriv (fun s=>q s X) t+U X*deriv (q t) X)/(2*q t X)|≤V^(4/3-loss)/65536 := by
  let θ : ℝ:=1/1000000
  let d:=(δ-c/3)/(1-c)
  have dp : 0<d:=div_pos (sub_pos.mpr sample) (by linarith only [weak])
  obtain ⟨C,c1,data⟩:=separated_scale_receiver_shallow_data (θ:=θ) (j:=3/4) (by norm_num [θ]) (by norm_num [θ]) (by norm_num [θ])
  obtain ⟨B,J,bp,j1,weigh⟩:=separated_scale_receiver_weak_flank C d (zero_le_one.trans c1) dp
  filter_upwards [data,separated_scale_receiver_weak_powers weak gain sample radius B J,
    reverse_joint_local_short_foot_powers (κ:=θ) (j:=3/4) (by norm_num [θ]) (by norm_num [θ]) (by norm_num [θ])] with V raw scale ps
  intro r h M φ hφ p epoch a t l u f past valid inside cap H shallow X R K hr q U g loss
  obtain ⟨speed,tp,close,jets⟩:=raw φ hφ p epoch a t l u f past valid inside cap shallow
  obtain ⟨V1,vk,high,eq,room,four,two⟩:=scale
  have hp:=zero_lt_one.trans_le V1
  let v:=V^(1-1/1000000000:ℝ)
  have vr : 1-θ/1000=(1-1/1000000000:ℝ):=by norm_num [θ]
  rw [vr] at close jets
  have me : M=V:=ps.2.1
  have K1:=j1.trans high
  have kr : 0<K^(-1/3+d):=Real.rpow_pos_of_pos (zero_lt_one.trans_le K1) _
  have footprint (y : ℝ) (hy : |y-X|≤2*K^(-1/3+d)) : |U y-speed|≤K:=by
    apply (close y _).trans vk
    change |y-X|≤h*M*V^(-θ)/16
    rw [me]
    apply le_trans hy
    have same : K^(-1/3+d)=R:=eq.symm
    rw [same];exact room
  have jj (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) : |iteratedDeriv i U X|≤C*K^(1+(i:ℝ)/3) := by
    exact (jets i lo hi).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) vk (by positivity)) (zero_le_one.trans c1))
  have price:=weigh (φ:=φ) (hφ:=hφ) (X:=X) tp high kr footprint jj
  have eqR : R=K^(-1/3+d):=eq
  have qeq : q=physicalTwoFlankWeight φ hφ (K^(-1/3+d)) kr K (31/25) (5/4):=by
    dsimp only [q];congr 1
  dsimp only [g]; rw [qeq]
  exact ⟨price.1.trans four,price.2.1.trans two,price.2.2.trans four⟩

end KS.Stability
