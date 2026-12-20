import KS.Stability.Localization.GibbsSmoothAndSupport
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 900000
/-- The nonnegative physical Gibbs test, including all four spatial jets,
the true first time slot on both end faces, and vanishing jets on both walls. -/
theorem local_gibbs_test_jets (a b l h g τ : ℝ) (_tp : 0<τ)
    (χ ψ : ℝ×ℝ→ℝ) (cχ : ContDiff ℝ (⊤ : ℕ∞) χ) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (cut : tsupport χ⊆Ioo a b ×ˢ Ioo l h) (nn : ∀ z,0≤χ z)
    (S St Sx : ℝ→ℝ→ℝ) (jS : GibbsSpaceJet (Icc a b) (Icc l h) 4 S)
    (cSt : ContinuousOn (Function.uncurry St) (Icc a b ×ˢ Icc l h))
    (dSt : ∀ t∈Ioo a b,∀ x∈Icc l h,HasDerivAt (fun s => S s x) (St t x) t)
    (dSx : ∀ t∈Icc a b,∀ x,HasDerivAt (S t) (Sx t x) x) :
    let V := fun t x => (ψ (t,x)-(S t x-g))/τ
    let E := fun t x => Real.exp (V t x)
    let K := fun (i : ℕ) t => iteratedDeriv i (fun x => χ (t,x)*E t x)
    let χt := fun z => fderiv ℝ χ z (1,0)
    let χx := fun z => fderiv ℝ χ z (0,1)
    let ψt := fun z => fderiv ℝ ψ z (1,0)
    let ψx := fun z => fderiv ℝ ψ z (0,1)
    let T := fun t x => E t x*(χt (t,x)+χ (t,x)*(ψt (t,x)-St t x)/τ)
    let R := Icc a b ×ˢ Icc l h
    (∀ i≤4,ContinuousOn (Function.uncurry (K i)) R) ∧ ContinuousOn (Function.uncurry T) R ∧
    (∀ i<4,∀ t∈Icc a b,∀ x,HasDerivAt (K i t) (K (i+1) t x) x) ∧
    (∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (fun s => K 0 s x) (T t x) t) ∧
    (∀ i : ℕ,∀ t∈Icc a b,K i t l=0 ∧ K i t h=0) ∧
    (∀ y,K 0 b y=0 ∧ K 0 a y=0) ∧ (∀ t x,0≤K 0 t x) ∧
    (∀ t∈Icc a b,∀ x,K 1 t x=E t x*(χx (t,x)+χ (t,x)*(ψx (t,x)-Sx t x)/τ)) := by
  intro V E K χt χx ψt ψx T R
  let I := Icc a b
  let J := Icc l h
  have smooth := local_gibbs_jet_from_smooth I J 4
  have constJ (k : ℝ) : GibbsSpaceJet I J 4 (fun _ _ => k) := smooth (fun _ => k) contDiff_const
  have P := smooth ψ cψ
  have C := smooth χ cχ
  have Vj : GibbsSpaceJet I J 4 V := by
    have H := ((P.add ((constJ (-1)).mul jS)).add (constJ g)).mul (constJ τ⁻¹)
    convert H using 1
    funext t x
    dsimp only [V]; ring
  have Ej := Vj.exp
  have Kj := (C.mul Ej).canonical
  obtain ⟨cxχ,ctχ,dxχ,dtχ⟩ := local_gibbs_coordinate_slots χ cχ
  obtain ⟨cxψ,ctψ,dxψ,dtψ⟩ := local_gibbs_coordinate_slots ψ cψ
  have ct : ContinuousOn (Function.uncurry T) R :=
    Ej.cont.mul (ctχ.continuous.continuousOn.add ((cχ.continuous.continuousOn.mul
      (ctψ.continuous.continuousOn.sub cSt)).div_const τ))
  have outside (t x : ℝ) (hz : (t,x)∉Ioo a b ×ˢ Ioo l h) := local_gibbs_support_faces (χ:=χ) E (fun hj => hz (cut hj))
  refine ⟨Kj.1,ct,Kj.2,?_,?_,?_,?_,?_⟩
  · intro t ht x hx
    by_cases inside : t∈Ioo a b
    · have vd := ((dtψ t x).sub ((dSt t inside x hx).sub_const g)).div_const τ
      have mul := (dtχ t x).mul vd.exp
      convert mul using 1
      · funext y; simp only [K,iteratedDeriv_zero,E,V,Pi.mul_apply,Pi.sub_apply]
      · simp only [T,E,V,χt,ψt,Pi.sub_apply]; ring
    · obtain ⟨_,D,Fc,Z⟩ := outside t x (fun p => inside p.1)
      have tv : T t x=0 := by dsimp only [T,χt]; rw [Fc,Z]; simp
      rw [tv]
      simpa only [K,iteratedDeriv_zero] using D
  · intro i t _
    exact ⟨(outside t l (fun hz => (lt_irrefl l) hz.2.1)).1 i,(outside t h (fun hz => (lt_irrefl h) hz.2.2)).1 i⟩
  · intro y
    exact ⟨(outside b y (fun hz => (lt_irrefl b) hz.1.2)).1 0,(outside a y (fun hz => (lt_irrefl a) hz.1.1)).1 0⟩
  · intro t x
    exact mul_nonneg (nn _) (Real.exp_pos _).le
  · intro t ht x
    have vd := ((dxψ t x).sub ((dSx t ht x).sub_const g)).div_const τ
    have mul := (dxχ t x).mul vd.exp
    change iteratedDeriv 1 (fun y => χ (t,y)*E t y) x=_
    rw [iteratedDeriv_one]
    have de := mul.deriv
    simp only [Pi.sub_apply] at de
    change deriv (fun y => χ (t,y)*E t y) x=_ at de
    rw [de]
    simp only [E,V,χx,ψx]; ring
end KS.Stability
