import ProductFibres
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/product-fibres/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ProductFibres).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 65 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ProductFibres.countable_tests
#print axioms ProductFibres.invisible_witnesses
#print axioms ProductFibres.frame_invariance
#print axioms ProductFibres.synchronized_difference
#print axioms ProductFibres.mass_pos
#print axioms ProductFibres.code_ratio
#print axioms ProductFibres.calendar_entropy
#print axioms ProductFibres.cube_grid
#print axioms ProductFibres.grid_cost
#print axioms ProductFibres.product_null
#print axioms ProductFibres.dimH_prod_real
#print axioms ProductFibres.chart_union
#print axioms ProductFibres.restored_translation
#print axioms ProductFibres.cut_correction
#print axioms ProductFibres.joint_rank
#print axioms ProductFibres.joint_price
#print axioms ProductFibres.analytic_arc_of_homogeneous
#print axioms ProductFibres.degree_two_derivative
#print axioms ProductFibres.line_identity
#print axioms ProductFibres.leaf_continue
#print axioms ProductFibres.pin_kills_leaf
#print axioms ProductFibres.support_injective
#print axioms ProductFibres.support_unique
#print axioms ProductFibres.dual_no_segment
#print axioms ProductFibres.radial_patch
#print axioms ProductFibres.radial_patch_inv
#print axioms ProductFibres.iterate_energy
#print axioms ProductFibres.lifted_net_decay
#print axioms ProductFibres.rounded_bounds
#print axioms ProductFibres.combined_deletion
#print axioms ProductFibres.two_scale_cap

#print axioms ProductFibres.pinned_distance_upper
#print axioms ProductFibres.pinned_norm_upper
#print axioms ProductFibres.PinSharpness.dist_sq_of_orthogonal
#print axioms ProductFibres.PinSharpness.null_radial_pins
#print axioms ProductFibres.PinSharpness.null_radial_pins_dimH
#print axioms ProductFibres.PinSharpness.radial_dist_sq
#print axioms ProductFibres.PinSphere.chart_inner
#print axioms ProductFibres.PinSphere.chart_unit
#print axioms ProductFibres.PinSphere.chart_dist_sq
#print axioms ProductFibres.PinSphere.chart_dist_bounds
#print axioms ProductFibres.PinRadialPatch.patch_dist_bounds
#print axioms ProductFibres.PinRadialPatch.dimH_patch_image
#print axioms ProductFibres.PinRadialPatch.radial_patch_sharpness
#print axioms ProductFibres.PinCubeDimension.dimH_prod_of_interior
#print axioms ProductFibres.PinCubeDimension.radial_cube_sharpness
#print axioms ProductFibres.RealRadialCantor.spaced
#print axioms ProductFibres.RealRadialCantor.radii_interval
#print axioms ProductFibres.RealRadialCantor.radii_dim
#print axioms ProductFibres.RealRadialCantor.radii_self_similar
#print axioms ProductFibres.RealRadialCantor.exists_radial_cantor
#print axioms ProductFibres.RealRadialCantor.nonintegral_radial_cube_example

#print axioms ProductFibres.AffineLeaf.affine_midpoint_closer
#print axioms ProductFibres.AffineLeaf.affine_leaf_flat_implies_kernel
#print axioms ProductFibres.AffineLeaf.affine_flat_image_eq_bot
#print axioms ProductFibres.AffineLeaf.exists_nonflat_affine_direction
#print axioms ProductFibres.AnalyticPatch.analyticAt_norm_sq
#print axioms ProductFibres.AnalyticPatch.analyticAt_chart
#print axioms ProductFibres.AnalyticPatch.analyticAt_radial_chart

#print axioms ProductFibres.ImplicitPinCharts.dimH_regular_zero_image
#print axioms ProductFibres.PinEquationJacobian.dimH_countable_pin_families

#print axioms ProductFibres.NormalRank.dense_anchors_from_normal_rank
#print axioms ProductFibres.NoOpenNormals.affine_normal_image_no_open

#print axioms ProductFibres.NormalImmersion.immersed_normals_span_strictly_larger
#print axioms ProductFibres.EuclideanNormalRank.euclidean_dense_anchors_from_immersed_patch

#print axioms ProductFibres.ConstantRankFiber.not_injOn_of_constant_rank
#print axioms ProductFibres.ImmersionFromInjective.injective_fderiv_somewhere_of_injOn
#print axioms ProductFibres.GeneralNormRank.general_norm_patch_anchors
#print axioms ProductFibres.GeneralNormRank.general_norm_dense_anchors

#print axioms ProductFibres.LeafSphereAnchors.spherical_leaf_normal_differences
#print axioms ProductFibres.CoordinateNormalRank.some_coordinate_minor_invertible
#print axioms ProductFibres.FlatLeafAnchors.const_on_flat_leaf
#print axioms ProductFibres.DenseProjectedPairs.dense_projected_pairs_preserve_rank
#print axioms ProductFibres.FlatLeafDenseWitness.flat_leaf_dense_witness
#print axioms ProductFibres.PinCoordinateCharts.exists_global_pin_chart
#print axioms ProductFibres.PinObservationCounting.dimH_of_countable_regular_observations
#print axioms ProductFibres.ExternalPinBound.dimH_pins_with_flat_leaf_certificates
#print axioms ProductFibres.ExternalPinFamilies.dimH_pins_fixed_or_moving

#print axioms ProductFibres.Slopes.part
#print axioms ProductFibres.Arm.dominated
#print axioms ProductFibres.Blocks.frame_dimension
#print axioms ProductFibres.Splice.reweight
#print axioms ProductFibres.Splice.two_scale
#print axioms ProductFibres.Stop.bounded_law
#print axioms ProductFibres.Stop.crossings
#print axioms ProductFibres.Splice.from_invariant_laws
#print axioms ProductFibres.Splice.joint.at_scale

#print axioms ProductFibres.Layers.discrete_layers
#print axioms ProductFibres.Layers.continuous_layers
#print axioms ProductFibres.Layers.from_product_laws
#print axioms ProductFibres.Layers.partitions.moving
#print axioms ProductFibres.Layers.partitions.enlarged
#print axioms ProductFibres.Layers.dyadic_decay
#print axioms ProductFibres.Layers.partitions.pair_kernel
