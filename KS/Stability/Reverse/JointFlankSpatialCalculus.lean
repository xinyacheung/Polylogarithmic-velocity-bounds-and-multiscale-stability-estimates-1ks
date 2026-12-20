import KS.Stability.PhysicalSpace.TwoFlankJointTimeFields
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Two genuine spatial jets on the physical time-space rectangle. -/
structure FlankSpatialJet (D : Set (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) where
  dx : ℝ → ℝ → ℝ
  ddx : ℝ → ℝ → ℝ
  c : ContinuousOn (Function.uncurry F) D
  cx : ContinuousOn (Function.uncurry dx) D
  cxx : ContinuousOn (Function.uncurry ddx) D
  d : ∀ p∈D,HasDerivAt (F p.1) (dx p.1 p.2) p.2
  dd : ∀ p∈D,HasDerivAt (dx p.1) (ddx p.1 p.2) p.2

namespace FlankSpatialJet
variable {D : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ}

noncomputable def add (F : FlankSpatialJet D f) (G : FlankSpatialJet D g) :
    FlankSpatialJet D (fun t x => f t x+g t x) :=
  ⟨fun t x => F.dx t x+G.dx t x,fun t x => F.ddx t x+G.ddx t x,F.c.add G.c,F.cx.add G.cx,F.cxx.add G.cxx,
    fun p h => (F.d p h).add (G.d p h),fun p h => (F.dd p h).add (G.dd p h)⟩

noncomputable def sub (F : FlankSpatialJet D f) (G : FlankSpatialJet D g) :
    FlankSpatialJet D (fun t x => f t x-g t x) :=
  ⟨fun t x => F.dx t x-G.dx t x,fun t x => F.ddx t x-G.ddx t x,F.c.sub G.c,F.cx.sub G.cx,F.cxx.sub G.cxx,
    fun p h => (F.d p h).sub (G.d p h),fun p h => (F.dd p h).sub (G.dd p h)⟩

noncomputable def scale (F : FlankSpatialJet D f) (k : ℝ) :
    FlankSpatialJet D (fun t x => k*f t x) :=
  ⟨fun t x => k*F.dx t x,fun t x => k*F.ddx t x,continuousOn_const.mul F.c,continuousOn_const.mul F.cx,continuousOn_const.mul F.cxx,
    fun p h => (F.d p h).const_mul k,fun p h => (F.dd p h).const_mul k⟩

noncomputable def mul (F : FlankSpatialJet D f) (G : FlankSpatialJet D g) :
    FlankSpatialJet D (fun t x => f t x*g t x) :=
  ⟨fun t x => F.dx t x*g t x+f t x*G.dx t x,fun t x => (F.ddx t x*g t x+F.dx t x*G.dx t x)+(F.dx t x*G.dx t x+f t x*G.ddx t x),F.c.mul G.c,(F.cx.mul G.c).add (F.c.mul G.cx),
    ((F.cxx.mul G.c).add (F.cx.mul G.cx)).add ((F.cx.mul G.cx).add (F.c.mul G.cxx)),
    fun p h => (F.d p h).mul (G.d p h),
    fun p h => ((F.dd p h).mul (G.d p h)).add ((F.d p h).mul (G.dd p h))⟩

noncomputable def compose (F : FlankSpatialJet D f) (h h₁ h₂ : ℝ → ℝ)
    (c₀ : ∀ p∈D,ContinuousAt h (f p.1 p.2))
    (c₁ : ∀ p∈D,ContinuousAt h₁ (f p.1 p.2))
    (c₂ : ∀ p∈D,ContinuousAt h₂ (f p.1 p.2))
    (d₀ : ∀ p∈D,HasDerivAt h (h₁ (f p.1 p.2)) (f p.1 p.2))
    (d₁ : ∀ p∈D,HasDerivAt h₁ (h₂ (f p.1 p.2)) (f p.1 p.2)) :
    FlankSpatialJet D (fun t x => h (f t x)) := by
  let J := fun t x => h₁ (f t x)*F.dx t x
  let JJ := fun t x => (h₂ (f t x)*F.dx t x)*F.dx t x+h₁ (f t x)*F.ddx t x
  have H (g : ℝ → ℝ) (cg : ∀ p∈D,ContinuousAt g (f p.1 p.2)) :
      ContinuousOn (fun p : ℝ × ℝ => g (f p.1 p.2)) D :=
    fun p hp => (cg p hp).comp_continuousWithinAt (f:=Function.uncurry f) (F.c p hp)
  exact ⟨J,JJ,H h c₀,(H h₁ c₁).mul F.cx,(((H h₂ c₂).mul F.cx).mul F.cx).add ((H h₁ c₁).mul F.cxx),
    fun p hp => (d₀ p hp).comp p.2 (F.d p hp),
    fun p hp => ((d₁ p hp).comp p.2 (F.d p hp)).mul (F.dd p hp)⟩
end FlankSpatialJet
end KS.Stability

