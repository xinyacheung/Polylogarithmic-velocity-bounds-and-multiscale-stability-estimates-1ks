import KS.Stability.JointWalls.WallRelativeDerivative
namespace KS.Stability
/-- Combining the derivative of the transfer with the two drift forms
cancels the relative velocity multiplying f' and both half-density slots.
Only the child material derivative of the cutoff remains. -/
theorem relative_wall_material_cancellation (U vm vc em ec dm dc y z η χ χ' f f' : ℝ)
    (hm : dm≠0) (hc : dc≠0) :
    η*χ*(((vc+ec*z-U)/dc)*f'+ec/(2*dc)*f)
      - ((vm+em*y-U)/dm)*((dm/dc)*η*(χ'*f+χ*f'))
      - em/(2*dm)*η*χ*f
      + η*((em/(2*dm)-ec/(2*dc))*χ*f+((vm+em*y-vc-ec*z)/dc)*(χ'*f+χ*f'))
    =η*((U-vc-ec*z)/dc)*χ'*f := by
  field_simp [hm,hc]; ring
end KS.Stability