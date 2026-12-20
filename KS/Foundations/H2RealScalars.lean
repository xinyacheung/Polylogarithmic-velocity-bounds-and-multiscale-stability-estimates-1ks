module

public import KS.Foundations.H2Embedding

/-! # Real scalars on the existing complex Bessel H² space -/

@[expose] public section
noncomputable section

namespace KS

/-- The real normed space uses the real action already defined by BesselPotentialSpace. -/
instance instH2RealNormedSpace : NormedSpace ℝ H2 where
  toModule := (BesselPotentialSpace.injective_toLp ℝ ℂ 2 2).module ℝ
    ({ toFun := fun U => U.toLp
       map_zero' := BesselPotentialSpace.toLp_zero
       map_add' := BesselPotentialSpace.toLp_add } : H2 →+ L2)
    (fun r U => BesselPotentialSpace.toLp_smul r U)
  norm_smul_le r U := by
    simpa only [← BesselPotentialSpace.toLp_smul, BesselPotentialSpace.norm_toLp_eq] using
      norm_smul_le r U.toLp

instance instH2RealComplexScalarTower : IsScalarTower ℝ ℂ H2 where
  smul_assoc r z U :=
    BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (smul_assoc r z U.toLp)

theorem h2_real_smul_eq_complex (r : ℝ) (U : H2) : r • U = (r : ℂ) • U :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (RCLike.real_smul_eq_coe_smul (K := ℂ) r U.toLp)

end KS
