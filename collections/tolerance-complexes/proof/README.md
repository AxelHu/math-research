# Lean supplement to Collapse and Leray bounds for tolerance complexes

Use Lean 4.29.0 and a clean checkout of [entropy-and-tensors](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d) at exactly the linked revision with the dependency revisions in its Lake manifest. The supplement contains new sources only. From the unpacked directory, run

```bash
bash verify.sh /absolute/path/to/entropy-and-tensors
```

This builds the four original libraries via Lake and compiles these eleven files to an empty temporary directory. The last steps check the route table and replay the eleven modules with leanchecker. The local audit used `bash verify.sh --overlay` with an independently checked absolute LEAN_PATH, no old objects for any of the new names and the historical base builds listed in the review. This is an incremental kernel replay. The previously built dependencies are imported.

| Read first | What it proves |
| --- | --- |
| [Profile](Profile.lean) | Exact authorized-set upper bounds for presentations and Leray number. The unit-cost count also governs arbitrary nonnegative integer costs at budget one. |
| [ProfileSharp](ProfileSharp.lean) | A single convex family for every pair of parameters, including zero dimensions and any necessary extra labels. Its induced obstruction works over all fields. |
| [Permission](Permission.lean) and [Price](Price.lean) | Restricted selection adapting the greedy construction in ToleranceClocks, with the same ticket order and new count of authorized witnesses. |
| [ExtremalGrid](ExtremalGrid.lean) | The two blocks of affine coordinates, with one coordinate eliminated in each. The type parameters r and b in Grid are one less than the two block lengths. |
| [LinkSharp](LinkSharp.lean) | Full nonvoid link statement and sharpness by moving from the link to a single cochain. The state argument uses the original, unshifted block lengths. |
| [SingletonClock](SingletonClock.lean), [GraphBound](GraphBound.lean) and [SingletonTransfer](SingletonTransfer.lean) | A presentation for every one-collapsible input, the graph bound and the weighted and colourful consequences. |
| [IncidenceBridge](IncidenceBridge.lean) and [OneBudget](OneBudget.lean) | The two encodings of complexes, passage from collapses to incidence-cochain vanishing, the six-label obstruction and removal of zero costs. |

The namespace is `ToleranceBundle`. See [Routes](Routes.lean) for 31 checked signatures and 15 dependency tests. The axiom check is transitive. The positive and negative path tests follow the declarations belonging to the selected project libraries. They record how a result is obtained. They do not establish its priority.

The grading of LerayColours counts labels. Ordinary augmented cohomological degree j is indexed by j+1. The standard duality with homology over a field is used in the paper. The graph lower bound in Lean uses the sharp two-simplex example and the transfer theorem. The weighted tree scan in the appendix is a paper proof. Its conclusion has a different formal proof through the interval presentation.
