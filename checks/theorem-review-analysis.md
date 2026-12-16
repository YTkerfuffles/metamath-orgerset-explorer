# Statement review of Orgerset mathematics

This review compares the main results below with their essential hypotheses,
conclusions and defining formulas in `orgerset.mm`, starting at `4a17be3`.
It includes the adapted Hilbert Space Explorer results, whose original credits
remain in the database. The review considers mathematical meaning. Proof
verification and the definition audit answer separate questions about formal
derivations and elimination of definitions.

Five Hilbert-space descriptions needed correction. The formulas of the named results
match the interpretations below. The correspondence with informal mathematics
has not been formally verified. Supporting lemmas were checked selectively.

## Corrections to the Hilbert space comments

* `xsspecval` and `xsspeccl` use `df-hpointspec`. With the usual operations on
  a complex linear space this tests when the shifted operator fails to be
  injective. For a linear operator this is the point spectrum. For example,
  the unilateral right shift on square-summable sequences is injective but
  misses the first basis vector. Zero belongs to its spectrum and lies
  outside its point spectrum.
* `xsunopnorm`, `xslnopunii` and `xselunop2` concern preservation of each
  vector's norm. A unitary operator can fail idempotence, as multiplication
  by the imaginary unit demonstrates. The statements give preservation,
  its converse assuming linearity and surjectivity, and the equivalence.

These changes leave all text outside Metamath comments byte-for-byte identical.

## Algebra and number theory

| Results | Meaning and checks |
| --- | --- |
| `cramer2cn`, `trippcrossd` | Cramer's two formulas satisfy the equations when the complex determinant is nonzero. The three-dimensional scalar triple product gives the two-by-two determinant of the cross-pair dot products with the correct sign. |
| `lmhmfitting`, `matevalch` | A power of a finite-dimensional endomorphism has complementary kernel and image. The characteristic polynomial evaluates to zero at its matrix over a commutative ring. |
| `ccmatjordan`, `ccmatjordanunique` | `df-matsim` uses an invertible intertwiner. In `df-jordanform` joins are ones directly above the diagonal, connect equal diagonal entries and cannot start at the last index. For eigenvalue −L, subtracting tops preceded by at least k+1 joins from those preceded by at least k counts exactly the blocks of size k+1. This includes singleton blocks. Size zero is allowed. |
| `ccspectral`, `rrspectral` | Finite-dimensional real or complex spaces, positive self-products for nonzero vectors and the self-adjoint identity give an eigenbasis with real eigenvalues. Both orthonormality and algebraic basis membership are explicit. |
| `ccmathermdiag`, `rematsymdiagorth`, `ccmathermrev`, `rematsymevre` | For finite index sets the columns of the change of basis are orthonormal and the diagonal entries real. The complex form conjugates its second argument. The real inverse is explicitly the transpose. The separate eigenvalue statements require a nonzero eigenvector and allow complex eigenvalues initially. |
| `vonmatdetvol` | A square real matrix on a finite coordinate set preserves Lebesgue measurability of images and scales volume by the absolute determinant. `df-voln` uses the measurable restriction of outer volume. `df-xmul` assigns zero to zero times infinity, covering singular maps on infinite-volume sets. |
| `aafinintsc`, `aintratint` | A finite family of algebraic numbers has a common nonzero integer multiplier making all of them algebraic integers. A rational algebraic integer is an integer. `df-za` and `df-itgo` require a monic polynomial. |
| `pi2irr`, `piirr`, `hermlind`, `pitrans` | The square of pi and pi itself are outside the rationals. The exponential of a nonzero algebraic number and pi itself lie outside the algebraic numbers. `df-aa` excludes the zero polynomial, `df-ef` uses the exponential series and `df-pi` uses the first positive sine zero. |

## Real and complex analysis

| Results | Meaning and checks |
| --- | --- |
| `ftc2extres` | The integral of a continuous extension of the interior derivative of a continuous function on a compact interval equals the difference of endpoint values. |
| `rpartslicedv`, `rc1ift`, `rc1imp` | `df-rjacat` requires an interior point and a total derivative in Euclidean distance. Rows are outputs, columns inputs. `df-rc1` requires a continuous Jacobian. The inverse is C¹ between open neighborhoods. In the implicit theorem the solved coordinate block is invertible. For each nearby free input, the graph gives existence and uniqueness within the stated neighborhood at the original function value. |
| `crpartnec`, `crpartsuff` | `df-ctor2` uses real then imaginary coordinates. The Jacobian columns are B and iB. The converse requires total real differentiability in addition to the two Cauchy–Riemann equations. |
| `cauchysconn`, `cauchyif`, `cauchyifdv` | `df-holo` fixes the exact open domain and requires a complex derivative throughout it. `df-pc1paths` and `df-cint` allow finitely many corners. Closed contours in simply connected domains integrate holomorphic functions to zero. The positively oriented circle formulas require the closed disk in the domain and an interior evaluation point. The kernels have first and second powers of the denominator, respectively. |
| `cxtaylor`, `binomcxpunit` | The Taylor partial sums converge to the function throughout the **open** disk, with coefficients given by iterated derivatives divided by factorials. The binomial expansion gives the principal power for an increment of modulus less than one. |
| `liouville`, `ftaliouville` | A bounded entire function equals its value at zero everywhere. Every complex polynomial of positive degree has a complex root. |
| `moreratri`, `morera`, `holorembnd`, `casoratiwseq` | The triangle test uses a continuous function and filled triangles in its open domain. The closed-path test also assumes path connectedness. Local boundedness gives an extension across an isolated puncture. Excluding both local boundedness and divergence in modulus gives sequences approaching the puncture with images tending to any prescribed complex value. |
| `holoidentity`, `holozeromultiplicity`, `holomaxmod`, `holomaxmodbd` | The identity theorem requires an interior accumulation point on a connected open set. The zero factorization uses a nonnegative integer exponent and states the product identity off the center. The holomorphic factor is nonzero at the center. An interior local maximum forces constancy. Boundary attainment uses boundedness and continuity on the closure. |
| `laurentannulus`, `laurentannulusuniq`, `windinginteger`, `cauchyresidue` | The negative Laurent series starts at degree −1. Both halves converge and their coefficients come from any intermediate circle. `df-winding` and `df-resat` both normalize by 2πi. The closed contour avoids the finite exceptional set in a simply connected open domain. The normalized integral is the sum of winding numbers times residues, allowing multiple windings and removable points. |
| `rmfinal` | This imported result of Mingli Yuan and Epistemic Frontier requires a nonempty proper simply connected open subset of the plane. Its map is bijective onto the open unit disk, and both the map and its inverse have derivatives throughout their respective domains. |

## Linear ordinary differential equations

`df-linode` fixes the exact solution domain and a positive order N. It sets
the Nth derivative equal to a sum of coefficients times derivatives of
orders 0 through N−1. Differentiation uses the real or complex variable as
specified. Solutions take complex values in both cases. `df-compode` adds
a final component for the right side, without introducing another initial
value.

| Results | Meaning and checks |
| --- | --- |
| `linodeiooeu`, `linodeioodim`, `linode2wrspan` | Continuous coefficients on a nonempty open real interval, possibly unbounded, give one solution per prescribed initial jet and complex dimension N. For order two, a nonzero Wronskian at one point gives a spanning pair on a connected open domain. |
| `linodeholoeu`, `linodeholodim`, `linodeholotay`, `linodeentireeu`, `linodeentiredim`, `linodeentiretay` | Holomorphic coefficients on a disk give existence and uniqueness for center data, dimension N, and Taylor convergence on the full open disk. Entire coefficients give the corresponding global claims at any complex center. |
| `linodefuchseu`, `linodefuchsdim` | For the coefficient of derivative j, multiplying by displacement to power N−j removes the allowed pole. Each side of a real singular point has its own initial data and dimension N. |
| `linodeindex`, `linodefrobex`, `linodefrobsolex`, `linode2frobres` | The indicial polynomial uses falling factorials and the sign of the right-side coefficients. A root with no other root a positive integer above it gives a normalized series solution. The second-order resonant formula allows a repeated root and a vanishing logarithmic coefficient while retaining a nonzero Wronskian. |
| `linodefrobside`, `linodefrobsidedim`, `linodefrobsideeu` | `df-frobser` expresses finite sums by closure under addition. On either real side the logarithm takes the positive distance as its argument. **For some smaller interval** every solution has an expansion with logarithm degree at most N−1. The dimension and initial-data results hold on every shorter interval. The expansion claim for all solutions is local. |

## Pearson limits

The three Wilson Gerald Ford statements use `df-multidist` for independent
trial allocations and `df-dstcvg` for convergence of probability laws at
continuity points of the limiting CDF. `df-chisqdist` integrates the product
standard normal density over inverse images under the sum of squares.

* `wgftsimple` uses k fixed positive bin probabilities summing to one, with
  k at least two. Expected counts are sample size times cell probability.
  The limit has k−1 degrees of freedom.
* `wgftconttable` conditions the independent row and column law on compatible
  positive margins. Sample size tends to infinity and every marginal
  proportion stays uniformly above zero. Expected counts are row total times
  column total divided by sample size. The limit has (r−1)(c−1) degrees of
  freedom.
* `wgftbinomial` uses s = K+2 trials per observation and an interior true
  probability. `df-fitbinompearson` divides total successes by total trials
  and assigns zero at the two degenerate estimates. The fitted limit has
  s−1 = K+1 degrees of freedom.

## Hilbert spaces and operators

`df-xchilc` combines completeness and the parallelogram law on a full complex
normed module. `df-xcpolarc` uses the convention linear in the first argument.
`xhfull` passes from the specified inner product of a subcomplex Hilbert
space when its scalars are all complex numbers.

| Results | Meaning and checks |
| --- | --- |
| `xcsubban`, `xcubth`, `xchtth` | Closedness is equivalent to completeness for a linear subspace of a complex Banach space. Pointwise boundedness of a family of bounded linear maps is equivalent to uniform boundedness of their unit-ball norms when the source is Banach. An everywhere-defined symmetric linear operator on a complex Hilbert space is bounded. |
| `xcminvec`, `xhlpj`, `xshmopidmpj`, `xselpjidm` | A complete linear subspace admits unique nearest points. A closed Hilbert subspace and its orthocomplement sum to the whole space. A Hermitian idempotent projects onto its range and projections are idempotent. |
| `xsriesz1`, `xsriesz2`, `xslnopcnre`, `xsadjbd1o` | A bounded linear functional is represented uniquely by an inner product with the representing vector second. A linear operator is continuous exactly when its unit-ball norm is finite. Taking adjoints permutes bounded linear operators bijectively. |
| `xsunopadj2`, `xseighmorth`, `xsunierri` | The adjoint of a unitary operator is its inverse. Distinct eigenvalues of a Hermitian operator have orthogonal eigenvectors. For two products of unitaries the operator-norm error is bounded by the sum of the corresponding two factor errors. |
| `xsfh1`, `xsfh2`, `xschirred`, `xssuperpos` | In the Hilbert lattice, commuting pairs give the two distributive identities. An element commuting with everything is bottom or top. Two distinct atoms have a third distinct atom below their join. `df-hjoin` uses double orthocomplement, and `df-hatomsof` uses covers of bottom. |
| `xs3oai`, `xs5oai`, `xsmayete3i`, `xsmayetes3i`, `xsgoeqi` | These are inclusions for closed Hilbert subspaces. The pairwise orthogonality conditions appear explicitly in the 5OA and Mayet hypotheses. Godowski's form uses a cycle of three Sasaki implications and the reverse of the first. The review covers the displayed forms, without comparing equivalent reformulations in the historical references. |
