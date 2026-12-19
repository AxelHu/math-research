import BinaryTransverse

/- The matrix computation, curve geometry and fixed point trace are
external inputs. The last theorem lists the exact numerical hypotheses
needed for the transverse dimension and the sum of the 41 layers. -/

#print BinaryTransverse.counts
#print BinaryTransverse.binomial
#print BinaryTransverse.layer
#check BinaryTransverse.Local.scalar_and_det
#check BinaryTransverse.Local.frobenius_shift
#check BinaryTransverse.Local.normal_coefficient
#check BinaryTransverse.Local.discriminant
#check BinaryTransverse.compression
#check BinaryTransverse.compression_of_independent
#check BinaryTransverse.label_check
#check BinaryTransverse.sum_check
#check BinaryTransverse.sizes
#check BinaryTransverse.exact_blocks
#check BinaryTransverse.locate
#check BinaryTransverse.first_forty
#check BinaryTransverse.last_known
#check BinaryTransverse.length_from_layers
#check BinaryTransverse.eleven
