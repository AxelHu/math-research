import LocalizedPerturbations

/-!
# The greedy selection in Section 3

Events are (start, depth) pairs measured in original symbols.
Use the list of candidates in increasing depth, with ties ordered by
increasing start. The doubled pair count is ordered, with the diagonal.
The retained count precedes the test of the next J symbols for availability.
-/

open LocalizedPerturbations

#print Candidate
#print overlap
#print near
#print conflict
#print step
#print greedy
#print closePairs
#check greedy_spec
#check through_depth
#check greedy_count
#check retained_lower_bound
#print axioms LocalizedPerturbations.through_depth
#print axioms LocalizedPerturbations.retained_lower_bound
