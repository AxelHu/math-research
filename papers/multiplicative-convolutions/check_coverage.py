from pathlib import Path
import re, sys

# Keep the TeX labels together with the theorem names that the paper's audit prints.
ROWS = {
 'products': ['BareAffineSystem.bare_product','OriginalArithmeticProductSet.arithmetic_product_set'],
 'main': ['BareAffineSystem.bare_analytic','OriginalTheoremOneTwo.original_theorem_one_two'],
 'examples': ['OriginalDistance.every_fixed_center','OriginalRadialDirection.every_center_surface','OriginalJointSquares.joint_full_spark_squares'],
 'clock': ['NormalizedClockStationarity.normalized_stationary_integral','ClockCesaroAllObservables.uniform_all_continuous'],
 'rates': ['HaarStationaryEntropyRate.original_haar_entropy_rate','GlobalOriginalRate.intrinsic_global_lsc','OriginalRateKernelInvariant.original_rates_equal_of_equal_kernel','GlobalOriginalRate.compact_original_increment','OriginalHaarUpperEntropyRate.original_haar_upper_entropy_increment'],
 'az': ['GlobalCalendarConcentration.compact_original_calendar'],
 'extra': ['StrictPrefixExtraPrecision.original_extra_precision','OriginalAffineExtraPrecision.affine_intercept_extra_precision'],
 'sublevel': ['OriginalUniformSublevel.unit_sphere'],
 'typical': ['OriginalTypicalDifferential.typical_differential'],
 'ek': ['SparseExceptionalAllArms.sparse_exceptional_all_arms'],
 'decay': ['HeterogeneousAnnularDecay.original_annular'],
 'weighted': ['BareWeightedCriterion.bare_weighted'],
 'finite': ['OriginalFiniteCutCorollary.both_cuts','OriginalFiniteCutCorollary.monomial_both_cuts'],
}
CONTEXT = ['ScalarDimensionAllLaws.all_scalar_dimensions','CorrelationGridBound.comparison','OriginalCorrelationDimension.product_of_correlation_dimensions','HausdorffLawProduct.independent_product']
INFO = {
 'products':'Nonzero constants are allowed; the set version is positive length, not interior.',
 'main':'Absolute continuity and an a.e. partition by actual disjoint raw product cylinders with local densities in L^(1+η); Ω is open, not necessarily the whole space.',
 'examples':'Every fixed center for distance and sphere direction (surface measure); all full-spark joint quadratic observations.',
 'clock':'The normalized Haar clock law is stationary; all continuous observables on the compact state space have uniform real-time Cesàro limits.',
 'rates':'The real-time rate exists, is lower semicontinuous on the entire matrix space, depends only on the kernel, and satisfies both increment estimates.',
 'az':'On any compact family in the full matrix space, one set controls the conditional entropies; the retained readout has a uniform small-ball bound after exponentially small expected deletion.',
 'extra':'The limit concerns actual conditional prefix information with independent Haar state, revealed labels and shifted grids; the affine intercept readout is included.',
 'sublevel':'Any norm on a finite-dimensional real space: on its unit sphere, a uniform power bound on every compact K inside the analytic domain.',
 'typical':'The original revealed-label product and rank condition imply the almost-everywhere full rate of the actual derivative.',
 'ek':'All sparse arms simultaneously: outside polynomially rare calendars, the large Fourier spectrum is covered by at most R^γ unit intervals.',
 'decay':'For independent base point and sparse calendar, the annular Fourier exceptional event has uniformly polynomially small probability.',
 'weighted':'Actual local densities and absolute continuity from the deficient-subspace weighted condition alone.',
 'finite':'All strict cuts imply absolute continuity; one strictly reversed cut implies singularity, including real exponent monomials of positive inputs. No equality conclusion.',
}

def theorem_labels(paper):
    blocks = re.findall(r'\\begin\{(thm|lem|prop|cor)\}(.*?)\\end\{\1\}', paper, re.S)
    result=[]
    for kind, body in blocks:
        labels=re.findall(r'\\label\{([^}]+)\}', body)
        if not labels:
            raise ValueError('Unlabelled theorem-like environment: '+body[:90])
        result.append(labels[0])
    return result

def render():
    out=['# Paper #162: theorem-to-Lean index','','This index matches every theorem, proposition, lemma and corollary environment in [the TeX source](paper.tex). The proofs start from the stated independent finite signed similarities; no separation or arithmetic condition is added. It indexes mathematical statements, not every explanatory sentence or reference in the article.','','| TeX label | Lean declarations | Scope |','|---|---|---|']
    def link(x):
        mod,thm=x.split('.')
        return f'[`{x}`](../../formal/MultiplicativeConvolutions/{mod}.lean)'
    for label,names in ROWS.items():
        out.append(f'| `{label}` | '+', '.join(map(link,names))+' | '+INFO[label]+' |')
    out+=['','**Dimension conventions (introduction).** '+', '.join(map(link,CONTEXT))+'. All real grid depths are used. The local and Shannon limits agree with the full-measure Hausdorff dimension for every original scalar law, including a Dirac law. The correlation comparison uses the distance of two independent copies, not an assumption that the correlation and Shannon dimensions coincide. The last entry applies the result directly on any probability space: the variables are a.e. measurable and independent, their laws are the specified self-similar marginals, and the dimension threshold is stated using the infimum of Hausdorff dimensions of Borel sets of full marginal probability.','','**Imported result.** The scalar self-similar exact-dimensionality input is proved by the fixed ExactOverlaps package in the repository lockfile. The project constructs the required stationary signed-system instance; the input is not introduced as a new axiom.','','**Reproduce from the repository root:**','','```sh','python3 papers/multiplicative-convolutions/check_coverage.py','lake build MultiplicativeConvolutions','lake env lean -j1 -t0 -DwarningAsError=true papers/multiplicative-convolutions/Audit.lean','```','','The Python check is only a link/coverage consistency test. The Lean build and transitive axiom check are separate; only propext, Classical.choice and Quot.sound are allowed.','']
    return '\n'.join(out)

def main():
    folder=Path(__file__).resolve().parent
    root=folder.parent.parent
    labels=theorem_labels((folder/'paper.tex').read_text())
    if labels!=list(ROWS):
        raise ValueError(f'Source statements and index disagree: {labels!r}')
    if (folder/'COVERAGE.md').read_text()!=render():
        raise ValueError('COVERAGE.md and its declaration index disagree')
    audit=(folder/'Audit.lean').read_text().splitlines()
    imports=(root/'formal/MultiplicativeConvolutions.lean').read_text().splitlines()
    for x in [x for names in ROWS.values() for x in names]+CONTEXT:
        mod,thm=x.split('.')
        path=root/'formal'/'MultiplicativeConvolutions'/f'{mod}.lean'
        if not re.search(r'^theorem\s+'+re.escape(thm)+r'\b',path.read_text(),re.M):
            raise ValueError(f'Declaration not found: {x}')
        if f'import MultiplicativeConvolutions.{mod}' not in imports or f'#print axioms MultiplicativeConvolutions.{x}' not in audit:
            raise ValueError(f'Not explicitly in the library/audit: {x}')
    print(f'COVERAGE_PASS: {len(labels)} theorem-like environments; {sum(map(len,ROWS.values()))} declarations plus {len(CONTEXT)} dimension checks')

if __name__=='__main__':
    if sys.argv[1:]==['--print-markdown']:
        print(render(),end='')
    elif sys.argv[1:]:
        raise SystemExit('usage: check_coverage.py [--print-markdown]')
    else:
        main()
