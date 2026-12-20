import KS.Stability.Flanks.WingSamplePrice
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

theorem macro_flank_pair_sample_price {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t rad h V D : ℝ} (tp : 0<t) (rp : 0<rad) (hp : 0<h) (vp : 0<V) (wide : 40*h*V≤rad)
    (dp : 0≤D) (cap : ∀ y,|(unitFlankKernel y).re|≤D)
    (p epoch z mL mR c d : ℝ) (cd : c≤d) (guard : Icc (z-3*rad) (z+3*rad)⊆Icc c d) :
    let o:=p*(t-epoch)
    let lab:=z+o
    let U:=physicalKSHeightSlope φ hφ t
    let v:=physicalKSGalileanVelocity φ hφ p epoch t
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let L:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') lab) t
    let R:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) lab) t
    (∫ x,η (lab-x)*(U x-L)^2)+(∫ x,η (x-lab)*(U x-R)^2)≤
      (2+12*D)*((∫ x in c..d,η (-(x-z))*(v x-mL)^2)+(∫ x in c..d,η (x-z)*(v x-mR)^2)) := by
  intro o lab U v η L R
  have left:=macro_flank_wing_sample_price φ hφ tp rp hp vp wide rp.ne' (s:= -1)
    (Or.inl ⟨rfl,rfl⟩) dp cap p epoch z mL c d cd guard
  have right:=macro_flank_wing_sample_price φ hφ tp rp hp vp wide (neg_ne_zero.mpr rp.ne') (s:=1)
    (Or.inr ⟨rfl,rfl⟩) dp cap p epoch z mR c d cd guard
  have e (y : ℝ) : y-p*(t-epoch)-z=y-(z+p*(t-epoch)):=by ring
  simp only [neg_one_mul,one_mul,e,neg_sub] at left right
  simp only [neg_sub] at *
  dsimp only [U,v,η,lab,o,L,R] at *
  linarith only [left,right]
end KS.Stability
