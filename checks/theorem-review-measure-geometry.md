# Review of measure theory, probability and geometry

The starting point was the Orgerset database at `4a17be3`. The review used
the actual conclusions, active hypotheses and definitions. It checked the
mathematical interpretations of the main results, including exceptional cases.
An interpretation still involves human judgment. Metamath verifies the
formal deductions. The [companion review](theorem-review-analysis.md) covers
analysis, algebra, number theory, Hilbert spaces and the three Pearson limits.

## Measure theory

| Labels | What the formulas say |
| --- | --- |
| `df-meas`, `df-prob`, `df-rrv` | A measure takes values in [0, +∞], vanishes on the empty set and is countably additive on disjoint measurable sets. Surjectivity would exclude finite measures. A probability measure has total mass one. A real random variable takes values in the real numbers with their Borel σ-algebra. The three comments have been corrected. |
| `df-itg2m`, `df-itgrm`, `df-itgcm`, `df-smblfn-ta` | The supremum uses dominated nonnegative finite-range measurable functions. Zero contributes zero on infinite-measure fibers. Signed integration subtracts negative from positive parts under integrability assumptions. Complex integration uses the real and imaginary parts in that order. Partial measurability uses the trace σ-algebra. |
| `itg2mmct`, `itg2mmctae`, `itg2mfatou` | The sequence consists of measurable, finite-valued nonnegative functions. The supremum and integrals may be infinite. The almost-everywhere version has one measurable null exception set. Fatou compares the integral of the supremum of tail infima with the supremum of the infima of the tail integrals, in the correct direction. |
| `itgrmdct`, `itgrmdctae`, `itgcmdct`, `itgcmdctae` | A nonnegative integrable majorant bounds the absolute values. The almost-everywhere versions require the limit to be measurable, with both components measurable in the complex case. The conclusion includes absolute integrability and convergence of integrals. No measure-completeness assumption is hidden. |
| `itg2mtonellixr`, `itgrmfubiniv`, `itgrmfubinih`, `itgrmfubinir`, `itgcmfubiniv`, `itgcmfubinih`, `itgcmfubinir` | The hypotheses supply a product measure with the rectangle values and countable covers of both spaces by finite-measure sets. Tonelli allows nonnegative extended values. Fubini requires absolute integrability. The exceptional sections are assigned zero before integration. Reversing the factors swaps the arguments of the integrand. |
| `pmeasext`, `pmeasextunq`, `df-sigagen` | The ring is closed under binary union and difference and contains the empty set. Countable additivity of the premeasure applies when the union belongs to the ring. The induced outer measure restricted to the generated σ-algebra extends the original premeasure. Uniqueness additionally assumes a countable cover of the union of the ring by ring members of finite premeasure. |

## Probability

| Labels | What the formulas say |
| --- | --- |
| `gaussitg`, `df-normdist`, `df-chisqdist` | The whole-line integral of exp(−x²) is √π. The normal parameter is variance, with a point mass for zero and normalizing denominator √(2πv) for positive v. Chi-squared with a positive integer number of degrees of freedom is the image of the standard Gaussian density under the sum of coordinate squares. |
| `df-rvexp`, `df-rvvar`, `rvexpadd`, `rvvaradd` | Finite first absolute moment gives a real expectation. Its absence gives the undefined value. Variance integrates the squared centered difference and may be infinite. Expectation is additive for integrable real variables. The variance addition theorem also assumes independence and uses extended addition. |
| `rvmarkov`, `rvchebyshev` | Both events include equality at a positive threshold C. Markov requires nonnegativity and divides the mean by C. Chebyshev centers at the mean, uses absolute deviation and divides variance by C², allowing infinite variance. |
| `df-rvfamind`, `df-rvind`, `df-dstcdf`, `df-dstcvg`, `rvclt` | Independence is the product law on every finite subfamily, including the empty one. The CDF includes its right endpoint. Convergence in distribution tests continuity points of the limit CDF. The scalar CLT uses a common law, finite second moment and positive variance. Each summand is centered and divided by the standard deviation, then the sum is divided by √n. |
| `rvcharuq`, `rvmgfexuq`, `rrnprojweak` | Equality of characteristic functions on the real line determines the law. Equality of finite moment generating functions on a nonempty open real interval also suffices. Convergence in distribution of every linear projection implies the open-set lower bound for weak convergence in finite nonzero dimension. |
| `df-rvmean`, `df-covmat`, `df-mvnorm`, `rrncltgausscov`, `rrncltmvnorm` | Entry (i,j) averages the product of centered coordinates. The Gaussian law uses the square root of the covariance quadratic form as projection scale, then translates by the mean. The vector CLT assumes a nonempty finite index set, identical laws, independence and finite coordinate second moments. It centers before summing and scales by 1/√n. The zero-mean limiting law has the covariance of the first observation, even for singular covariance. The open-set conclusion quantifies every real number strictly below the limit probability. |
| `buffonindicator` | The distance is uniform on (0,D/2), the angle on (0,π) and 0 < L ≤ D. The strict crossing event uses distance below (L/2)sin(angle). Normalizing both integrals gives 2L/(Dπ). Endpoint contact is excluded. |

## Geometry

| Labels | What the formulas say |
| --- | --- |
| `thales`, `cevaconv` | The angle at the third circle point is ±π/2 with both endpoints excluded. The converse of Ceva uses the three interior parameters in (0,1), the cyclic product and a common point satisfying three signed-area equations. It asserts existence. Extended sidelines can allow parallel lines. |
| `pascalhex`, `crossmeetincd` | In order 1,3,5,2,6,4, the pairs of opposite sides are 13/26, 52/41 and 35/64. Their cross-product representatives have zero scalar triple product. The quadratic form is nonzero. The algebraic identity remains true in degenerate cases. The comment now distinguishes a zero product from a projective point at infinity. |
| `df-polyloop`, `df-polyfill`, `df-tricover`, `polytriangulate`, `pick` | The closed polygonal path is injective before its endpoint. Its open connected filling has the loop as boundary and obeys the affine bounds on the vertices. The cover contains N−2 nondegenerate triangles with pairwise disjoint interiors. The area is I + B/2 − 1, counting all boundary lattice points, including nonvertices. |
| `feuerbachcontact`, `feuerbachcoinc`, `feuerbachequil`, `feuerbachint`, `feuerbachexc`, `feuerbachinward` | In unit circumcircle coordinates the squared roots give the vertices. The nine-point center is their sum divided by two and the radius is 1/2. Contact means a unique common point. The signed radius selects internal or external tangency. The zero root sum, when the circles coincide, is treated separately. The side-line interpretation uses distinct squared vertices. |
| `cubecube` | A finite set of distinct positive side lengths indexes axis-aligned cubes. Half-open intervals fix boundary assignment. Every piece lies in the large cube and every point belongs to exactly one piece. The conclusion forces the index set to contain only the original side length. |
| `ppindep` | This imported result exhibits both a model of TarskiG satisfying TarskiGE and one failing it. Dimension conditions are separate. |
