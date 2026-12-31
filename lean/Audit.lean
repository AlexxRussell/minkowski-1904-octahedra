import Octa.Octahedron
import Octa.Face
import Octa.Volume
import Octa.Transfer
import Octa.StrictTransfer
import Octa.Residual

-- Part 3 (discrete obstruction)
#print axioms Octahedron.counting_bound
#print axioms Octahedron.no_smaller_period

-- Part 1 (signed-face algebra & density implication)
#print axioms Octa.Face.taxicab_eq_max
#print axioms Octa.Face.face_iff
#print axioms Octa.Face.signed_face_iff
#print axioms Octa.Face.signed_competitor_forms
#print axioms Octa.Face.separation_iff
#print axioms Octa.Face.signed_competitors_separation_iff
#print axioms Octa.Face.primary_unique
#print axioms Octa.Face.long_unique
#print axioms Octa.Face.primary_long_iff
#print axioms Octa.Face.long_long_iff
#print axioms Octa.Face.signed_rows_bound
#print axioms Octa.Density.Allocation.finite_centers
#print axioms Octa.Density.measurableSet_covered
#print axioms Octa.Density.finite_hits
#print axioms Octa.Density.covered_volume_le
#print axioms Octa.Density.eventually_volume_fraction_lt
#print axioms Octa.Density.isBoundedUnder_volume_fraction
#print axioms Octa.Density.limsup_volume_fraction_le
#print axioms Octa.Density.limsup_coordinate_fraction_le

-- Part 2 (conditional algebraic transfer implications)
#print axioms Octa.Transfer.combine_charges
#print axioms Octa.Transfer.up_to_seven
#print axioms Octa.Transfer.local_transfer
#print axioms Octa.Transfer.periodic_balance
#print axioms Octa.StrictTransfer.aggregate
#print axioms Octa.StrictTransfer.transfer
#print axioms Octa.StrictTransfer.eight
#print axioms Octa.StrictTransfer.nine_to_seventeen
#print axioms Octa.StrictTransfer.fifteen
#print axioms Octa.StrictTransfer.eighteen
#print axioms Octa.StrictTransfer.three_lines
