import KS.Stability.SeparatedScales.ReceiverClockBox
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- The selected phase of the gated energy on its fixed laboratory box is
precisely a minimizing phase for the whole-line square test. Both the
factor one-half and the true measured profile are preserved. -/
theorem separated_scale_receiver_clock_touch
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {t a b rad M drift epoch m A : ℝ}
    (tp:0<t) (ht:t∈Icc a b) (rp:0<rad) (vp:0≤M)
    (Y:ℝ→ℝ) (travel:∀ u∈Icc a b,|Y u-Y a|≤M*(u-a))
    (Φ η : ℝ→ℝ) (cΦ:Continuous Φ) (cη:Continuous η)
    (outside:∀ x,2< |x| → η x=0) :
    let z:=fun u=>Y u+drift*(u-epoch)
    let W:=(M+|drift|)*(b-a)+3*rad
    let l:=z a-W
    let u:=z a+W
    let ψ:=fun x=>η ((x-z t)/rad)
    let U:=physicalKSHeightSlope φ hφ t
    let k:=A^(1/3:ℝ)
    let Q:=fun Z=>∫ x,(ψ x)^2*(U x-m-A*Φ (k*(x-Z)))^2
    let G:=fun Z=>∫ x in l..u,(ψ x)^2*(U x-(m+A*Φ (k*(x-Z))))^2/2
    let E:=sInf (range G)
    l<z t-2*rad ∧ z t+2*rad<u ∧ (∀ x∈({l,u}:Set ℝ),∀ n : ℕ,iteratedDeriv n ψ x=0) ∧
    ∀ ξ:ℝ,E=G ξ ↔ ∀ Z,Q ξ≤Q Z := by
  intro z W l u ψ U k Q G E
  obtain ⟨lx,ux,ends,full⟩:=separated_scale_receiver_clock_box rp vp Y travel η outside t ht
  have lu:l≤u:=by change l<z t-2*rad at lx;change z t+2*rad<u at ux;linarith
  have cu:Continuous U:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have eq (Z:ℝ): G Z=Q Z/2:=by
    let f:=fun x=>(U x-m-A*Φ (k*(x-Z)))^2
    have cf:Continuous f:=((cu.sub continuous_const).sub (continuous_const.mul (cΦ.comp (continuous_const.mul (continuous_id.sub continuous_const))))).pow 2
    have R (x:ℝ):U x-(m+A*Φ (k*(x-Z)))=U x-m-A*Φ (k*(x-Z)):=by ring
    dsimp only [G,Q]
    simp_rw [R]
    rw [intervalIntegral.integral_div]
    exact congrArg (fun q:ℝ=>q/2) (full f cf cη)
  have nn (Z:ℝ):0≤G Z:=by rw [eq];exact div_nonneg (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
  have bound : BddBelow (range G):=⟨0,fun _ ⟨Z,h⟩=>h ▸ nn Z⟩
  refine ⟨lx,ux,ends,?_⟩
  intro ξ
  constructor
  · intro equality Z
    have cmp:=csInf_le bound (mem_range_self Z)
    change E≤G Z at cmp;rw [equality,eq,eq] at cmp;linarith only [cmp]
  · intro best
    apply le_antisymm (csInf_le bound (mem_range_self ξ))
    apply le_csInf (range_nonempty G)
    rintro g ⟨Z,rfl⟩
    rw [eq,eq];exact div_le_div_of_nonneg_right (best Z) (by norm_num)

end KS.Stability
