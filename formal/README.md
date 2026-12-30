# Formal proofs

[Home](../README.md) · [Papers](../papers/README.md) · [Reproduction](../tools/README.md)

[Earlier libraries](https://github.com/AxelHu/entropy-and-tensors/tree/main/formal) retain their original names. Each entry file imports a directory with the same stem. The last two columns distinguish direct Lean library imports from companion papers linked in the TeX. A citation need not be a formal dependency, and some mathematical dependencies have no import.

For the exact boundary between machine proofs, manuscript arguments and examples, follow a paper number.

| No. | Entry point | Source | Imports | Cites |
| ---: | --- | --- | --- | --- |
| [129](../papers/sidon-sextics/) | [`SidonSextics`](SidonSextics.lean) | [9 modules](SidonSextics/) | — | — |
| [130](../papers/sidon-places/) | [`SidonPlaces`](SidonPlaces.lean) | [single file](SidonPlaces.lean) | — | — |
| [131](../papers/dickson-surfaces/) | [`DicksonSurfaces`](DicksonSurfaces.lean) | [5 modules](DicksonSurfaces/) | — | [129](../papers/sidon-sextics/) |
| [132](../papers/reciprocal-projections/) | [`ReciprocalProjections`](ReciprocalProjections.lean) | [single file](ReciprocalProjections.lean) | — | — |
| [133](../papers/quintic-tangents/) | [`QuinticTangents`](QuinticTangents.lean) | [5 modules](QuinticTangents/) | — | — |
| [134](../papers/sidon-transfer/) | [`SidonTransfer`](SidonTransfer.lean) | [14 modules](SidonTransfer/) | — | — |
| [135](../papers/hermitian-normals/) | [`HermitianNormals`](HermitianNormals.lean) | [5 modules](HermitianNormals/) | [QuinticTangents](QuinticTangents.lean) | [133](../papers/quintic-tangents/) |
| [136](../papers/prime-switching/) | [`PrimeSwitching`](PrimeSwitching.lean) | [single file](PrimeSwitching.lean) | — | — |
| [137](../papers/divided-quintic/) | [`DividedQuintic`](DividedQuintic.lean) | [6 modules](DividedQuintic/) | — | [133](../papers/quintic-tangents/), [135](../papers/hermitian-normals/) |
| [138](../papers/quadratic-progressions/) | [`QuadraticProgressions`](QuadraticProgressions.lean) | [single file](QuadraticProgressions.lean) | — | — |
| [139](../papers/vertical-quintic/) | [`VerticalQuintic`](VerticalQuintic.lean) | [6 modules](VerticalQuintic/) | — | [133](../papers/quintic-tangents/), [135](../papers/hermitian-normals/), [137](../papers/divided-quintic/) |
| [140](../papers/prime-fermat/) | [`PrimeFermat`](PrimeFermat.lean) | [single file](PrimeFermat.lean) | — | — |
| [141](../papers/quintic-scales/) | [`QuinticScales`](QuinticScales.lean) | [6 modules](QuinticScales/) | — | [133](../papers/quintic-tangents/), [135](../papers/hermitian-normals/), [137](../papers/divided-quintic/), [139](../papers/vertical-quintic/) |
| [142](../papers/sextic-contacts/) | [`SexticContacts`](SexticContacts.lean) | [single file](SexticContacts.lean) | — | [140](../papers/prime-fermat/) |
| [143](../papers/quintic-coefficient/) | [`QuinticCoefficient`](QuinticCoefficient.lean) | [4 modules](QuinticCoefficient/) | — | [133](../papers/quintic-tangents/), [137](../papers/divided-quintic/), [139](../papers/vertical-quintic/), [141](../papers/quintic-scales/) |
| [144](../papers/quintic-trees/) | [`QuinticTrees`](QuinticTrees.lean) | [single file](QuinticTrees.lean) | — | — |
| [145](../papers/trace-switching/) | [`TraceSwitching`](TraceSwitching.lean) | [9 modules](TraceSwitching/) | — | — |
| [146](../papers/sextic-trees/) | [`SexticTrees`](SexticTrees.lean) | [single file](SexticTrees.lean) | — | — |
| [147](../papers/sidon-peaks/) | [`SidonPeaks`](SidonPeaks.lean) | [6 modules](SidonPeaks/) | — | — |
| [148](../papers/septic-sections/) | [`SepticSections`](SepticSections.lean) | [single file](SepticSections.lean) | — | — |
| [149](../papers/trace-completion/) | [`TraceCompletion`](TraceCompletion.lean) | [1 modules](TraceCompletion/) | — | — |
| [150](../papers/quintic-zooms/) | [`QuinticZooms`](QuinticZooms.lean) | [single file](QuinticZooms.lean) | — | — |
| [151](../papers/orbit-images/) | [`OrbitImages`](OrbitImages.lean) | [48 modules](OrbitImages/) | — | — |
| [152](../papers/thirteen-directions/) | [`ThirteenDirections`](ThirteenDirections.lean) | [single file](ThirteenDirections.lean) | — | — |
| [153](../papers/gaussian-pins/) | [`GaussianPins`](GaussianPins.lean) | [59 modules](GaussianPins/) | — | — |
| [154](../papers/eight-planes/) | [`EightPlanes`](EightPlanes.lean) | [single file](EightPlanes.lean) | — | — |
| [155](../papers/rotation-bands/) | [`PinnedBands`](PinnedBands.lean) | [6 modules](PinnedBands/) | — | [151](../papers/orbit-images/), [153](../papers/gaussian-pins/), [162](../papers/multiplicative-convolutions/) |
| [156](../papers/septic-quadrics/) | [`SepticQuadrics`](SepticQuadrics.lean) | [single file](SepticQuadrics.lean) | — | — |
| [157](../papers/tangent-bands/) | [`TangentBands`](TangentBands.lean) | [4 modules](TangentBands/) | — | [151](../papers/orbit-images/), [153](../papers/gaussian-pins/), [155](../papers/rotation-bands/) |
| [158](../papers/semifield-markers/) | [`SemifieldMarkers`](SemifieldMarkers.lean) | [34 modules](SemifieldMarkers/) | — | [132](../papers/reciprocal-projections/) |
| [159](../papers/observed-bands/) | [`ObservedBands`](ObservedBands.lean) | [53 modules](ObservedBands/) | [PeakFlat](PeakFlat.lean), [TangentBands](TangentBands.lean) | [151](../papers/orbit-images/), [153](../papers/gaussian-pins/), [155](../papers/rotation-bands/), [157](../papers/tangent-bands/), [161](../papers/peak-flat/) |
| [160](../papers/trace-directions/) | [`TraceDirections`](TraceDirections.lean) | [1 modules](TraceDirections/) | — | [158](../papers/semifield-markers/) |
| [161](../papers/peak-flat/) | [`PeakFlat`](PeakFlat.lean) | [296 modules](PeakFlat/) | — | [164](../papers/resonant-clocks/) |
| [162](../papers/multiplicative-convolutions/) | [`MultiplicativeConvolutions`](MultiplicativeConvolutions.lean) | [651 modules](MultiplicativeConvolutions/) | [OrbitImages](OrbitImages.lean) | [151](../papers/orbit-images/) |
| [163](../papers/peak-coeff/) | [`PeakCoeff`](PeakCoeff.lean) | [117 modules](PeakCoeff/) | [PeakFlat](PeakFlat.lean) | [161](../papers/peak-flat/) |
| [164](../papers/resonant-clocks/) | [`ResonantClocks`](ResonantClocks.lean) | [61 modules](ResonantClocks/) | [MultiplicativeConvolutions](MultiplicativeConvolutions.lean), [ProductFibres](ProductFibres.lean) | [151](../papers/orbit-images/), [162](../papers/multiplicative-convolutions/) |
| [165](../papers/coordinate-laws/) | [`CoordinateLaws`](CoordinateLaws.lean) | [50 modules](CoordinateLaws/) | — | [151](../papers/orbit-images/) |
| [166](../papers/product-fibres/) | [`ProductFibres`](ProductFibres.lean) | [64 modules](ProductFibres/) | [ConditionalPowers](ConditionalPowers.lean), [GaussianPins](GaussianPins.lean), [ResonantClocks](ResonantClocks.lean) | [153](../papers/gaussian-pins/), [155](../papers/rotation-bands/), [164](../papers/resonant-clocks/) |
| [167](../papers/joint-cap/) | [`JointCap`](JointCap.lean) | [102 modules](JointCap/) | — | [151](../papers/orbit-images/), [157](../papers/tangent-bands/), [159](../papers/observed-bands/) |
| [168](../papers/conditional-powers/) | [`ConditionalPowers`](ConditionalPowers.lean) | [860 modules](ConditionalPowers/) | [GaussianPins](GaussianPins.lean), [MultiplicativeConvolutions](MultiplicativeConvolutions.lean), [ProductFibres](ProductFibres.lean), [ResonantClocks](ResonantClocks.lean), [TangentBands](TangentBands.lean) | [153](../papers/gaussian-pins/), [157](../papers/tangent-bands/), [164](../papers/resonant-clocks/), [166](../papers/product-fibres/) |
| [170](../papers/moving-exceptions/) | [`MovingExceptions`](MovingExceptions.lean) | [105 modules](MovingExceptions/) | — | — |
| [172](../papers/quadratic-rank/) | [`QuadraticRank`](QuadraticRank.lean) | [18 modules](QuadraticRank/) | — | [170](../papers/moving-exceptions/) |
| [173](../papers/analytic-spectrum/) | [`AnalyticSpectrum`](AnalyticSpectrum.lean) | [32 modules](AnalyticSpectrum/) | — | [151](../papers/orbit-images/), [167](../papers/joint-cap/) |
| [174](../papers/pencil-components/) | [`PencilComponents`](PencilComponents.lean) | [12 modules](PencilComponents/) | — | [172](../papers/quadratic-rank/) |
| [175](../papers/critical-tubes/) | [`CriticalTubes`](CriticalTubes.lean) | [5 modules](CriticalTubes/) | — | [167](../papers/joint-cap/) |
| [176](../papers/elliptic-traces/) | [`EllipticTraces`](EllipticTraces.lean) | [6 modules](EllipticTraces/) | — | [174](../papers/pencil-components/) |
| [177](../papers/smooth-images/) | [`SmoothImages`](SmoothImages.lean) | [15 modules](SmoothImages/) | — | [151](../papers/orbit-images/), [167](../papers/joint-cap/), [173](../papers/analytic-spectrum/) |
| [178](../papers/plane-traces/) | [`PlaneTraces`](PlaneTraces.lean) | [2 modules](PlaneTraces/) | — | [174](../papers/pencil-components/), [176](../papers/elliptic-traces/) |
| [179](../papers/secant-thresholds/) | [`SecantThresholds`](SecantThresholds.lean) | [single file](SecantThresholds.lean) | — | — |
| [180](../papers/ninth-degree-traces/) | [`NonicTraces`](NonicTraces.lean) | [2 modules](NonicTraces/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/) |
| [181](../papers/chain-dynamics/) | [`ChainDynamics`](ChainDynamics.lean) | [37 modules](ChainDynamics/) | [AnalyticSpectrum](AnalyticSpectrum.lean) | — |
| [182](../papers/trace-reflection/) | [`TraceReflection`](TraceReflection.lean) | [3 modules](TraceReflection/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [180](../papers/ninth-degree-traces/) |
| [183](../papers/entropy-incidence/) | [`EntropyIncidence`](EntropyIncidence.lean) | [24 modules](EntropyIncidence/) | — | [177](../papers/smooth-images/) |
| [184](../papers/secant-completions/) | [`SecantCompletions`](SecantCompletions.lean) | [2 modules](SecantCompletions/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [180](../papers/ninth-degree-traces/), [182](../papers/trace-reflection/) |
| [185](../papers/sharp-chain/) | [`SharpChain`](SharpChain.lean) | [104 modules](SharpChain/) | — | — |
| [186](../papers/table-frequencies/) | [`TableFrequencies`](TableFrequencies.lean) | [16 modules](TableFrequencies/) | — | — |
| [187](../papers/linear-rate/) | [`LinearRate`](LinearRate.lean) | [60 modules](LinearRate/) | [ChainDynamics](ChainDynamics.lean) | — |
| [188](../papers/binary-transverse/) | [`BinaryTransverse`](BinaryTransverse.lean) | [5 modules](BinaryTransverse/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [180](../papers/ninth-degree-traces/), [182](../papers/trace-reflection/), [184](../papers/secant-completions/) |
| [189](../papers/boolean-mixing/) | [`BooleanMixing`](BooleanMixing.lean) | [15 modules](BooleanMixing/) | — | — |
| [190](../papers/mixture-costs/) | [`MixtureCosts`](MixtureCosts.lean) | [4 modules](MixtureCosts/) | — | [175](../papers/critical-tubes/) |
| [191](../papers/rank-two-dynamics/) | [`RankTwoDynamics`](RankTwoDynamics.lean) | [33 modules](RankTwoDynamics/) | [ChainDynamics](ChainDynamics.lean), [LinearRate](LinearRate.lean) | — |
| [192](../papers/marked-secants/) | [`MarkedSecants`](MarkedSecants.lean) | [8 modules](MarkedSecants/) | — | [180](../papers/ninth-degree-traces/), [182](../papers/trace-reflection/), [184](../papers/secant-completions/), [196](../papers/line-arrangement-cutoff/) |
| [194](../papers/slice-oscillations/) | [`SliceOscillations`](SliceOscillations.lean) | [334 modules](SliceOscillations/) | [ConditionalPowers](ConditionalPowers.lean) | [153](../papers/gaussian-pins/), [168](../papers/conditional-powers/) |
| [195](../papers/boolean-layers/) | [`BooleanLayers`](BooleanLayers.lean) | [14 modules](BooleanLayers/) | — | — |
| [196](../papers/line-arrangement-cutoff/) | [`LineArrangementCutoff`](LineArrangementCutoff.lean) | [9 modules](LineArrangementCutoff/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [180](../papers/ninth-degree-traces/), [182](../papers/trace-reflection/), [184](../papers/secant-completions/), [188](../papers/binary-transverse/) |
| [197](../papers/chain-optima/) | [`ChainOptima`](ChainOptima.lean) | [79 modules](ChainOptima/) | [SharpChain](SharpChain.lean) | — |
| [198](../papers/plane-diagonals/) | [`PlaneDiagonals`](PlaneDiagonals.lean) | [10 modules](PlaneDiagonals/) | [LineArrangementCutoff](LineArrangementCutoff.lean) | [180](../papers/ninth-degree-traces/), [188](../papers/binary-transverse/), [196](../papers/line-arrangement-cutoff/) |
| [199](../papers/death-kernels/) | [`DeathKernels`](DeathKernels.lean) | [14 modules](DeathKernels/) | — | — |
| [200](../papers/exterior-lifting/) | [`ExteriorLifting`](ExteriorLifting.lean) | [10 modules](ExteriorLifting/) | — | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [180](../papers/ninth-degree-traces/), [182](../papers/trace-reflection/), [196](../papers/line-arrangement-cutoff/), [198](../papers/plane-diagonals/) |
| [201](../papers/boolean-threshold/) | [`BooleanThreshold`](BooleanThreshold.lean) | [14 modules](BooleanThreshold/) | — | — |
| [202](../papers/two-indicators/) | [`TwoIndicators`](TwoIndicators.lean) | [23 modules](TwoIndicators/) | — | [175](../papers/critical-tubes/) |
| [203](../papers/boolean-replicas/) | [`BooleanReplicas`](BooleanReplicas.lean) | [single file](BooleanReplicas.lean) | — | — |
| [204](../papers/even-cotangent-top/) | [`EvenCotangentTop`](EvenCotangentTop.lean) | [19 modules](EvenCotangentTop/) | [PlaneDiagonals](PlaneDiagonals.lean) | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [196](../papers/line-arrangement-cutoff/), [198](../papers/plane-diagonals/), [200](../papers/exterior-lifting/) |
| [205](../papers/rare-gates/) | [`RareGates`](RareGates.lean) | [single file](RareGates.lean) | — | — |
| [206](../papers/priority-costs/) | [`PriorityCosts`](PriorityCosts.lean) | [8 modules](PriorityCosts/) | — | — |
| [207](../papers/power-recovery/) | [`PowerRecovery`](PowerRecovery.lean) | [24 modules](PowerRecovery/) | — | — |
| [208](../papers/penultimate-even/) | [`PenultimateEven`](PenultimateEven.lean) | [12 modules](PenultimateEven/) | [PlaneDiagonals](PlaneDiagonals.lean) | [174](../papers/pencil-components/), [178](../papers/plane-traces/), [196](../papers/line-arrangement-cutoff/), [198](../papers/plane-diagonals/), [200](../papers/exterior-lifting/), [204](../papers/even-cotangent-top/) |
| [209](../papers/chain-spectra/) | [`ChainSpectra`](ChainSpectra.lean) | [37 modules](ChainSpectra/) | — | — |
| [210](../papers/three-indicators/) | [`ThreeIndicators`](ThreeIndicators.lean) | [47 modules](ThreeIndicators/) | — | — |
| [211](../papers/tangent-chains/) | [`TangentChains`](TangentChains.lean) | [92 modules](TangentChains/) | [ChainOptima](ChainOptima.lean) | — |
| [212](../papers/priority-chains/) | [`PriorityChains`](PriorityChains.lean) | [15 modules](PriorityChains/) | [ThreeIndicators](ThreeIndicators.lean) | — |
| [213](../papers/drifting-orders/) | [`PhaseLattices`](PhaseLattices.lean) | [single file](PhaseLattices.lean) | — | — |
| [214](../papers/separated-indicators/) | [`SeparatedIndicators`](SeparatedIndicators.lean) | [48 modules](SeparatedIndicators/) | [ThreeIndicators](ThreeIndicators.lean) | — |
| [215](../papers/sharp-remainder/) | [`SharpRemainder`](SharpRemainder.lean) | [29 modules](SharpRemainder/) | — | — |
| [216](../papers/truncated-entropy/) | [`TruncatedEntropy`](TruncatedEntropy.lean) | [1 modules](TruncatedEntropy/) | — | — |
| [217](../papers/exposure-length/) | [`ExposureLength`](ExposureLength.lean) | [111 modules](ExposureLength/) | [TangentChains](TangentChains.lean) | — |
| [218](../papers/quarter-slices/) | [`QuarterSlices`](QuarterSlices.lean) | [15 modules](QuarterSlices/) | [SliceOscillations](SliceOscillations.lean) | — |
| [219](../papers/cone-contacts/) | [`ContactProfiles`](ContactProfiles.lean) | [13 modules](ContactProfiles/) | — | — |
| [220](../papers/finite-height-deficit/) | [`FiniteHeightDeficit`](FiniteHeightDeficit.lean) | [21 modules](FiniteHeightDeficit/) | [TwoIndicators](TwoIndicators.lean) | — |
| [221](../papers/equal-atom-stability/) | [`AtomPerturbations`](AtomPerturbations.lean) | [15 modules](AtomPerturbations/) | — | — |
| [222](../papers/window-products/) | [`WindowProducts`](WindowProducts.lean) | [single file](WindowProducts.lean) | — | — |
| [223](../papers/analytic-overlaps/) | [`AnalyticOverlaps`](AnalyticOverlaps.lean) | [164 modules](AnalyticOverlaps/) | — | — |
| [224](../papers/return-entropy/) | [`ReturnEntropy`](ReturnEntropy.lean) | [14 modules](ReturnEntropy/) | — | — |
| [226](../papers/finite-height-grids/) | [`FiniteHeightGrids`](FiniteHeightGrids.lean) | [24 modules](FiniteHeightGrids/) | — | — |
| [230](../papers/rare-levels/) | [`RareLevels`](RareLevels.lean) | [35 modules](RareLevels/) | [TwoIndicators](TwoIndicators.lean) | — |
| [232](../papers/entropy-tangents/) | [`EntropyTangents`](EntropyTangents.lean) | [12 modules](EntropyTangents/) | — | — |
| [234](../papers/no-single-window/) | [`NoSingleWindow`](NoSingleWindow.lean) | [9 modules](NoSingleWindow/) | — | — |
| [236](../papers/bounded-remainder/) | [`BoundedRemainder`](BoundedRemainder.lean) | [16 modules](BoundedRemainder/) | [EntropyTangents](EntropyTangents.lean) | — |
| [238](../papers/spectral-thresholds/) | [`SpectralThresholds`](SpectralThresholds.lean) | [34 modules](SpectralThresholds/) | — | — |
| [240](../papers/optimal-grids/) | [`OptimalGrids`](OptimalGrids.lean) | [9 modules](OptimalGrids/) | [BoundedRemainder](BoundedRemainder.lean) | — |
| [242](../papers/atomic-profiles/) | [`AtomicProfiles`](AtomicProfiles.lean) | [49 modules](AtomicProfiles/) | [SpectralThresholds](SpectralThresholds.lean) | — |
| [244](../papers/variation-tests/) | [`VariationTests`](VariationTests.lean) | [15 modules](VariationTests/) | — | — |
| [246](../papers/distinct-pressure/) | [`DistinctPressure`](DistinctPressure.lean) | [87 modules](DistinctPressure/) | — | — |
| [247](../papers/weighted-spectrum/) | [`WeightedSpectrum`](WeightedSpectrum.lean) | [94 modules](WeightedSpectrum/) | — | — |
| [248](../papers/early-saturation/) | [`EarlySaturation`](EarlySaturation.lean) | [5 modules](EarlySaturation/) | — | — |
| [249](../papers/dependent-overlaps/) | [`DependentOverlaps`](DependentOverlaps.lean) | [18 modules](DependentOverlaps/) | — | — |
| [250](../papers/delayed-fibres/) | [`DelayedFibres`](DelayedFibres.lean) | [9 modules](DelayedFibres/) | — | — |
| [251](../papers/dependent-rotations/) | [`DependentRotations`](DependentRotations.lean) | [184 modules](DependentRotations/) | — | — |
| [252](../papers/real-multipliers/) | [`RealMultipliers`](RealMultipliers.lean) | [88 modules](RealMultipliers/) | — | — |
| [253](../papers/common-states/) | [`CommonStates`](CommonStates.lean) | [39 modules](CommonStates/) | — | — |
| [254](../papers/holomorphic-overlaps/) | [`HolomorphicOverlaps`](HolomorphicOverlaps.lean) | [137 modules](HolomorphicOverlaps/) | [AnalyticOverlaps](AnalyticOverlaps.lean), [DistinctPressure](DistinctPressure.lean) | — |
| [255](../papers/common-extrema/) | [`CommonExtrema`](CommonExtrema.lean) | [15 modules](CommonExtrema/) | [CommonStates](CommonStates.lean) | — |
| [256](../papers/holomorphic-pressure/) | [`ProjectiveMultipliers`](ProjectiveMultipliers.lean) | [15 modules](ProjectiveMultipliers/) | — | — |
| [257](../papers/slice-windows/) | [`SliceWindows`](SliceWindows.lean) | [15 modules](SliceWindows/) | — | — |
| [258](../papers/two-strips/) | [`TwoStrips`](TwoStrips.lean) | [41 modules](TwoStrips/) | — | — |
| [259](../papers/joint-rank/) | [`JointRank`](JointRank.lean) | [12 modules](JointRank/) | — | — |
| [260](../papers/holomorphic-spectra/) | [`HolomorphicSpectra`](HolomorphicSpectra.lean) | [9 modules](HolomorphicSpectra/) | — | — |
| [261](../papers/curved-fibres/) | [`CurvedFibres`](CurvedFibres.lean) | [17 modules](CurvedFibres/) | — | — |
| [262](../papers/mobius-overlaps/) | [`MobiusOverlaps`](MobiusOverlaps.lean) | [76 modules](MobiusOverlaps/) | — | — |
| [263](../papers/joint-images/) | [`JointImages`](JointImages.lean) | [16 modules](JointImages/) | — | — |
| [264](../papers/fibre-entropy/) | [`FibreEntropy`](FibreEntropy.lean) | [24 modules](FibreEntropy/) | [TwoStrips](TwoStrips.lean) | — |
| [265](../papers/compact-orbit/) | [`CompactOrbit`](CompactOrbit.lean) | [27 modules](CompactOrbit/) | — | — |
| [266](../papers/rotating-products/) | [`RotatingProducts`](RotatingProducts.lean) | [38 modules](RotatingProducts/) | — | — |
| [267](../papers/spread-projections/) | [`SpreadProjections`](SpreadProjections.lean) | [23 modules](SpreadProjections/) | — | — |
| [268](../papers/sparse-returns/) | [`SparseReturns`](SparseReturns.lean) | [34 modules](SparseReturns/) | [FibreEntropy](FibreEntropy.lean), [ReturnEntropy](ReturnEntropy.lean) | — |
| [269](../papers/pinned-profiles/) | [`PinnedProfiles`](PinnedProfiles.lean) | [36 modules](PinnedProfiles/) | [SpreadProjections](SpreadProjections.lean) | — |
| [270](../papers/cut-overlaps/) | [`CutOverlaps`](CutOverlaps.lean) | [3187 modules](CutOverlaps/) | [AnalyticOverlaps](AnalyticOverlaps.lean), [CommonStates](CommonStates.lean), [DependentOverlaps](DependentOverlaps.lean), [DistinctPressure](DistinctPressure.lean), [HolomorphicOverlaps](HolomorphicOverlaps.lean), [MobiusOverlaps](MobiusOverlaps.lean), [ProjectiveMultipliers](ProjectiveMultipliers.lean), [RealMultipliers](RealMultipliers.lean) | — |
| [271](../papers/pinned-marginals/) | [`PairedEntropy`](PairedEntropy.lean) | [44 modules](PairedEntropy/) | [PinnedProfiles](PinnedProfiles.lean) | — |
| [272](../papers/lattice-stationarity/) | [`LatticeStationarity`](LatticeStationarity.lean) | [13 modules](LatticeStationarity/) | — | — |
| [273](../papers/irregular-pins/) | [`IrregularPins`](IrregularPins.lean) | [54 modules](IrregularPins/) | [PairedEntropy](PairedEntropy.lean) | — |
| [275](../papers/reflected-pins/) | [`ReflectedPins`](ReflectedPins.lean) | [97 modules](ReflectedPins/) | — | — |
| [276](../papers/spectral-sampling/) | [`SpectralSampling`](SpectralSampling.lean) | [31 modules](SpectralSampling/) | — | — |
| [277](../papers/planar-pins/) | [`PlanarPins`](PlanarPins.lean) | [51 modules](PlanarPins/) | [IrregularPins](IrregularPins.lean) | — |
| [278](../papers/quarter-gap/) | [`QuarterGap`](QuarterGap.lean) | [18 modules](QuarterGap/) | — | — |
| [279](../papers/circle-lists/) | [`CircleLists`](CircleLists.lean) | [139 modules](CircleLists/) | — | — |
| [280](../papers/outer-entropy/) | [`OuterEntropy`](OuterEntropy.lean) | [8 modules](OuterEntropy/) | — | — |
| [281](../papers/angular-ranks/) | [`TerminalDensity`](TerminalDensity.lean) | [64 modules](TerminalDensity/) | — | — |
| [282](../papers/plane-gap/) | [`PlaneGap`](PlaneGap.lean) | [34 modules](PlaneGap/) | — | — |
| [284](../papers/attained-profiles/) | [`ExactProfiles`](ExactProfiles.lean) | [12 modules](ExactProfiles/) | — | — |
| [286](../papers/vertical-prediction/) | [`VerticalPrediction`](VerticalPrediction.lean) | [19 modules](VerticalPrediction/) | — | — |
| [290](../papers/two-lines/) | [`TwoLines`](TwoLines.lean) | [69 modules](TwoLines/) | — | — |
| [292](../papers/derivative-decay/) | [`DerivativeDecay`](DerivativeDecay.lean) | [29 modules](DerivativeDecay/) | — | — |
| [294](../papers/smooth-dissonance/) | [`SmoothDissonance`](SmoothDissonance.lean) | [18 modules](SmoothDissonance/) | — | — |
| [296](../papers/critical-partners/) | [`CriticalPartners`](CriticalPartners.lean) | [30 modules](CriticalPartners/) | — | — |
| [300](../papers/conformal-fibres/) | [`ConformalFibres`](ConformalFibres.lean) | [22 modules](ConformalFibres/) | — | — |
| [302](../papers/semigroup-limits/) | [`SemigroupLimits`](SemigroupLimits.lean) | [26 modules](SemigroupLimits/) | — | [292](../papers/derivative-decay/) |
| [303](../papers/phase-detection/) | [`PhaseDetection`](PhaseDetection.lean) | [63 modules](PhaseDetection/) | — | — |
| [304](../papers/fourier-envelopes/) | [`FourierEnvelopes`](FourierEnvelopes.lean) | [27 modules](FourierEnvelopes/) | [SemigroupLimits](SemigroupLimits.lean) | [302](../papers/semigroup-limits/) |
| [305](../papers/phase-scales/) | [`PhaseScales`](PhaseScales.lean) | [31 modules](PhaseScales/) | [PhaseDetection](PhaseDetection.lean) | — |
| [306](../papers/restriction-moments/) | [`RestrictionMoments`](RestrictionMoments.lean) | [40 modules](RestrictionMoments/) | [FourierEnvelopes](FourierEnvelopes.lean), [SemigroupLimits](SemigroupLimits.lean) | [302](../papers/semigroup-limits/), [304](../papers/fourier-envelopes/) |
| [307](../papers/conic-detection/) | [`ConicDetection`](ConicDetection.lean) | [51 modules](ConicDetection/) | [PhaseDetection](PhaseDetection.lean) | — |
| [308](../papers/critical-nullity/) | [`CriticalNullity`](CriticalNullity.lean) | [12 modules](CriticalNullity/) | — | — |
| [309](../papers/high-degree/) | [`HighDegree`](HighDegree.lean) | [13 modules](HighDegree/) | [PhaseDetection](PhaseDetection.lean) | — |
| [310](../papers/sharp-critical/) | [`SharpCritical`](SharpCritical.lean) | [8 modules](SharpCritical/) | — | — |
| [311](../papers/critical-absorption/) | [`CriticalAbsorption`](CriticalAbsorption.lean) | [18 modules](CriticalAbsorption/) | — | — |
| [312](../papers/interpolation-height/) | [`InterpolationHeight`](InterpolationHeight.lean) | [7 modules](InterpolationHeight/) | — | [305](../papers/phase-scales/) |
| [313](../papers/klein-game/) | [`KleinGame`](KleinGame.lean) | [16 modules](KleinGame/) | — | — |
| [314](../papers/flat-endpoints/) | [`FlatEndpoints`](FlatEndpoints.lean) | [13 modules](FlatEndpoints/) | — | — |
| [315](../papers/barrier-fronts/) | [`BarrierFronts`](BarrierFronts.lean) | [16 modules](BarrierFronts/) | — | — |
| [316](../papers/barrier-phase/) | [`BarrierPhase`](BarrierPhase.lean) | [29 modules](BarrierPhase/) | — | — |
| [317](../papers/profile-rigidity/) | [`ProfileRigidity`](ProfileRigidity.lean) | [5 modules](ProfileRigidity/) | — | — |
| [318](../papers/small-characteristic/) | [`SmallCharacteristic`](SmallCharacteristic.lean) | [19 modules](SmallCharacteristic/) | — | [309](../papers/high-degree/) |
| [319](../papers/klein-correlations/) | [`KleinCorrelations`](KleinCorrelations.lean) | [22 modules](KleinCorrelations/) | — | [313](../papers/klein-game/) |
| [320](../papers/finite-contacts/) | [`FiniteContacts`](FiniteContacts.lean) | [5 modules](FiniteContacts/) | — | — |
| [321](../papers/cayley-game/) | [`CayleyGame`](CayleyGame.lean) | [43 modules](CayleyGame/) | — | [313](../papers/klein-game/), [319](../papers/klein-correlations/) |
| [322](../papers/prime-obstruction/) | [`PrimeObstruction`](PrimeObstruction.lean) | [73 modules](PrimeObstruction/) | [CayleyGame](CayleyGame.lean) | [321](../papers/cayley-game/) |
| [323](../papers/local-pollard/) | [`LocalPollard`](LocalPollard.lean) | [79 modules](LocalPollard/) | [TerminalDensity](TerminalDensity.lean) | — |
| [324](../papers/pinned-fourier/) | [`PinnedFourier`](PinnedFourier.lean) | [21 modules](PinnedFourier/) | — | — |
| [325](../papers/trigonometric-gaps/) | [`TrigonometricGaps`](TrigonometricGaps.lean) | [42 modules](TrigonometricGaps/) | — | — |
| [326](../papers/slice-coarea/) | [`SliceCoarea`](SliceCoarea.lean) | [13 modules](SliceCoarea/) | — | — |
| [327](../papers/triality-slices/) | [`TrialitySlices`](TrialitySlices.lean) | [13 modules](TrialitySlices/) | — | — |
| [328](../papers/labelled-trees/) | [`LabelledTrees`](LabelledTrees.lean) | [15 modules](LabelledTrees/) | — | — |
| [329](../papers/full-dimensional-fibres/) | [`FullFibres`](FullFibres.lean) | [single file](FullFibres.lean) | — | — |
| [330](../papers/ultrametric-moduli/) | [`UltrametricModuli`](UltrametricModuli.lean) | [single file](UltrametricModuli.lean) | — | — |
| [331](../papers/smooth-deformations/) | [`SmoothDeformations`](SmoothDeformations.lean) | [single file](SmoothDeformations.lean) | — | — |
| [332](../papers/uniform-inverse-images/) | [`UniformInverseImages`](UniformInverseImages.lean) | [single file](UniformInverseImages.lean) | — | — |
| [333](../papers/lattice-defects/) | [`LatticeDefects`](LatticeDefects.lean) | [8 modules](LatticeDefects/) | [ReturnEntropy](ReturnEntropy.lean) | — |
| [334](../papers/transcendental-slopes/) | [`TranscendentalSlopes`](TranscendentalSlopes.lean) | [single file](TranscendentalSlopes.lean) | — | — |
| [335](../papers/section-programs/) | [`SectionPrograms`](SectionPrograms.lean) | [single file](SectionPrograms.lean) | — | — |
| [336](../papers/binary-transition/) | [`BinaryTransition`](BinaryTransition.lean) | [single file](BinaryTransition.lean) | [DependentOverlaps](DependentOverlaps.lean) | — |
| [337](../papers/bounded-incidence/) | [`BoundedIncidence`](BoundedIncidence.lean) | [single file](BoundedIncidence.lean) | — | — |
| [338](../papers/reverse-laws/) | [`ReverseLaws`](ReverseLaws.lean) | [single file](ReverseLaws.lean) | — | — |
| [339](../papers/localized-perturbations/) | [`LocalizedPerturbations`](LocalizedPerturbations.lean) | [single file](LocalizedPerturbations.lean) | — | — |
| [340](../papers/entropy-slopes/) | [`EntropySlopes`](EntropySlopes.lean) | [52 modules](EntropySlopes/) | [EntropyIncrements](EntropyIncrements.lean) | — |
| [341](../papers/entropy-increments/) | [`EntropyIncrements`](EntropyIncrements.lean) | [82 modules](EntropyIncrements/) | — | — |
| [342](../papers/entropy-subgroups/) | [`EntropySubgroups`](EntropySubgroups.lean) | [100 modules](EntropySubgroups/) | [EntropyIncrements](EntropyIncrements.lean) | — |
| [343](../papers/entropy-second-order/) | [`EntropySecondOrder`](EntropySecondOrder.lean) | [92 modules](EntropySecondOrder/) | [EntropyIncrements](EntropyIncrements.lean) | — |
| [344](../papers/prime-entropy/) | [`PrimeEntropy`](PrimeEntropy.lean) | [14 modules](PrimeEntropy/) | [EntropySubgroups](EntropySubgroups.lean) | — |
| [345](../papers/ternary-projections/) | [`TernaryProjections`](TernaryProjections.lean) | [7 modules](TernaryProjections/) | [CutOverlaps](CutOverlaps.lean) | — |
| [346](../papers/one-state-pair/) | [`OneStatePair`](OneStatePair.lean) | [16 modules](OneStatePair/) | [CutOverlaps](CutOverlaps.lean), [TernaryProjections](TernaryProjections.lean), [Unbounded](../monographs/exact-overlaps/quotients/states/Unbounded.lean) | — |
| [347](../papers/common-graphs/) | [CommonGraphsTwoRows](../standalone/llt-graphs/formal/CommutingLifts/CommonGraphsTwoRows.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [348](../papers/modular-defect/) | [ModularDefectMelting](../standalone/llt-graphs/formal/CommutingLifts/ModularDefectMelting.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [349](../papers/bicumulants/) | [BicumulantsStatement](../standalone/llt-graphs/formal/CommutingLifts/BicumulantsStatement.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [350](../papers/matroid-tests/) | [MatroidTestsOrder](../standalone/llt-graphs/formal/CommutingLifts/MatroidTestsOrder.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [351](../papers/fusion/) | [BalancedFusionSeparation](../standalone/llt-graphs/formal/CommutingLifts/BalancedFusionSeparation.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [352](../papers/fusion-characters/) | [FusionCharactersMinimum](../standalone/llt-graphs/formal/CommutingLifts/FusionCharactersMinimum.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [353](../papers/truncated-flags/) | [TruncatedFlagsDetector](../standalone/llt-graphs/formal/CommutingLifts/TruncatedFlagsDetector.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [354](../papers/paired-flags/) | [PairedFlagsMatching](../standalone/llt-graphs/formal/CommutingLifts/PairedFlagsMatching.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [355](../papers/peterson-jets/) | [PetersonJetsFive](../standalone/llt-graphs/formal/CommutingLifts/PetersonJetsFive.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [356](../papers/endpoint-fusion/) | [EndpointFusionEuler](../standalone/llt-graphs/formal/CommutingLifts/EndpointFusionEuler.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [357](../papers/fusion-bases/) | [FusionBasesLifting](../standalone/llt-graphs/formal/CommutingLifts/FusionBasesLifting.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [358](../papers/fusion-minors/) | [FusionMinorsEliminate](../standalone/llt-graphs/formal/CommutingLifts/FusionMinorsEliminate.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [359](../papers/fusion-cartier/) | [FusionCartierTransfer](../standalone/llt-graphs/formal/CommutingLifts/FusionCartierTransfer.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [360](../papers/jet-top/) | [JetTopDetection](../standalone/llt-graphs/formal/CommutingLifts/JetTopDetection.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [361](../papers/jet-next/) | [JetNextAssembly](../standalone/llt-graphs/formal/CommutingLifts/JetNextAssembly.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [362](../papers/springer-cuts/) | [SpringerCutsSwaps](../standalone/llt-graphs/formal/CommutingLifts/SpringerCutsSwaps.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [363](../papers/unit-cuts/) | [UnitCutsProduct](../standalone/llt-graphs/formal/CommutingLifts/UnitCutsProduct.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [364](../papers/cut-walls/) | [CutWallsWeyl](../standalone/llt-graphs/formal/CommutingLifts/CutWallsWeyl.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [365](../papers/wheel-bound/) | [WheelBoundTransport](../standalone/llt-graphs/formal/CommutingLifts/WheelBoundTransport.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [366](../papers/orbital-web/) | [OrbitalWebRank](../standalone/llt-graphs/formal/CommutingLifts/OrbitalWebRank.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [367](../papers/double-pass/) | [DoublePassRuns](../standalone/llt-graphs/formal/CommutingLifts/DoublePassRuns.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [368](../papers/tied-blocks/) | [TiedBlocksLong](../standalone/llt-graphs/formal/CommutingLifts/TiedBlocksLong.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [369](../papers/power-bridge/) | [PowerBridgeIntersection](../standalone/llt-graphs/formal/CommutingLifts/PowerBridgeIntersection.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [370](../papers/double-mark/) | [DoubleMarkMixedBox](../standalone/llt-graphs/formal/CommutingLifts/DoubleMarkMixedBox.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [371](../papers/three-lane/) | [ThreeLaneLex](../standalone/llt-graphs/formal/CommutingLifts/ThreeLaneLex.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [372](../papers/graphic-cuts/) | [GraphicCutsCycles](../standalone/llt-graphs/formal/CommutingLifts/GraphicCutsCycles.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [373](../papers/word-boards/) | [WordBoardsCollision](../standalone/llt-graphs/formal/CommutingLifts/WordBoardsCollision.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [374](../papers/prism-arcs/) | [PrismArcsTorsion](../standalone/chromatic-homology/formal/CommutingLifts/PrismArcsTorsion.lean) | [Separate project](../standalone/chromatic-homology/) | See project | — |
| [375](../papers/chromatic-slice/) | [ChromaticSliceHigher](../standalone/chromatic-homology/formal/CommutingLifts/ChromaticSliceHigher.lean) | [Separate project](../standalone/chromatic-homology/) | See project | — |
| [376](../papers/chromatic-tail/) | [ChromaticTailTruncatedForms](../standalone/chromatic-homology/formal/CommutingLifts/ChromaticTailTruncatedForms.lean) | [Separate project](../standalone/chromatic-homology/) | See project | — |
| [377](../papers/graph-adjoint/) | [CommutingLeavesOnset](../standalone/chromatic-homology/formal/CommutingLifts/CommutingLeavesOnset.lean) | [Separate project](../standalone/chromatic-homology/) | See project | — |
| [378](../papers/witt-layers/) | [WittLayersIdentify](../standalone/block-invariants/formal/CommutingLifts/WittLayersIdentify.lean) | [Separate project](../standalone/block-invariants/) | See project | — |
| [379](../papers/marked-layers/) | [MarkedLayersCounts](../standalone/block-invariants/formal/CommutingLifts/MarkedLayersCounts.lean) | [Separate project](../standalone/block-invariants/) | See project | — |
| [380](../papers/pointed-blocks/) | [PointedBlocksCutoff](../standalone/block-invariants/formal/CommutingLifts/PointedBlocksCutoff.lean) | [Separate project](../standalone/block-invariants/) | See project | — |
| [381](../papers/graphs/) | [Forest](../standalone/commuting-matrices/formal/CommutingLifts/Forest.lean) | [Separate project](../standalone/commuting-matrices/) | See project | — |
| [382](../papers/comparison/) | [JordanBoundary](../standalone/commuting-matrices/formal/CommutingLifts/JordanBoundary.lean) | [Separate project](../standalone/commuting-matrices/) | See project | — |
| [383](../papers/incidence/) | [CommutingTriple](../standalone/commuting-matrices/formal/CommutingLifts/CommutingTriple.lean) | [Separate project](../standalone/commuting-matrices/) | See project | — |
| [384](../papers/filtered-triangles/) | [FilteredTrianglesLift](../standalone/llt-graphs/formal/CommutingLifts/FilteredTrianglesLift.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [385](../papers/ribbon-filtration/) | [RibbonFiltrationDiagram](../standalone/llt-graphs/formal/CommutingLifts/RibbonFiltrationDiagram.lean) | [Separate project](../standalone/llt-graphs/) | See project | — |
| [386](../papers/smooth/) | [SmoothLocusCut](../standalone/commuting-matrices/formal/CommutingLifts/SmoothLocusCut.lean) | [Separate project](../standalone/commuting-matrices/) | See project | — |
| [387](../papers/jets/) | [RamifiedTest](../standalone/commuting-matrices/formal/CommutingLifts/RamifiedTest.lean) | [Separate project](../standalone/commuting-matrices/) | See project | — |
| [388](../papers/nested/) | [NestedIdealsAppend](../standalone/curve-flags/formal/CommutingLifts/NestedIdealsAppend.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [389](../papers/flags/) | [FlagThresholds](../standalone/curve-flags/formal/CommutingLifts/FlagThresholds.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [390](../papers/defect/) | [FlagNormal](../standalone/curve-flags/formal/CommutingLifts/FlagNormal.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [391](../papers/shift/) | [ShearFiltration](../standalone/curve-flags/formal/CommutingLifts/ShearFiltration.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [392](../papers/parabolic/) | [MarkedJets](../standalone/curve-flags/formal/CommutingLifts/MarkedJets.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [393](../papers/torus/) | [PowerTransfer](../standalone/curve-flags/formal/CommutingLifts/PowerTransfer.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [394](../papers/cyclic/) | [CyclicLifting](../standalone/curve-flags/formal/CommutingLifts/CyclicLifting.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [395](../papers/slopes/) | [SlopesCut](../standalone/curve-flags/formal/CommutingLifts/SlopesCut.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [396](../papers/rectangles/) | [RectanglesOptimizer](../standalone/curve-flags/formal/CommutingLifts/RectanglesOptimizer.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [397](../papers/meridian/) | [BranchTransfer](../standalone/curve-flags/formal/CommutingLifts/BranchTransfer.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [398](../papers/blowdown/) | [BlowdownBoundary](../standalone/curve-flags/formal/CommutingLifts/BlowdownBoundary.lean) | [Separate project](../standalone/curve-flags/) | See project | — |
| [399](../papers/four-xor/) | [Statement](../standalone/four-xor/Statement.lean) | [Separate project](../standalone/four-xor/) | See project | — |
| [400](../papers/tensor-prices/) | [Statement](../standalone/tensor-prices/Statement.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [401](../papers/square-repair/) | [Experiment](../standalone/tensor-prices/formal/SquareRepair/Experiment.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [402](../papers/overlap-periods/) | [Period](../standalone/tensor-prices/formal/SquareRepair/Period.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [403](../papers/observation-rank/) | [Extremum](../standalone/tensor-prices/formal/RankTransport/Extremum.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [404](../papers/simultaneous-coordinates/) | [Strings](../standalone/tensor-prices/formal/Splitting/Strings.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [405](../papers/submodule-chains/) | [ChainAction](../standalone/tensor-prices/formal/ChainComparison/ChainAction.lean) | [Separate project](../standalone/tensor-prices/) | See project | — |
| [406](../papers/ordered-cancellation/) | [OrderedChecks](../standalone/tensor-prices/comparison/OrderedChecks.lean) | [Separate project](../standalone/tensor-prices/comparison/) | See project | — |
| [407](../papers/squarefree-readouts/) | [ScalarCriterion](../standalone/tensor-prices/extension/formal/ScalarCriterion.lean) | [Separate project](../standalone/tensor-prices/extension/) | See project | — |
