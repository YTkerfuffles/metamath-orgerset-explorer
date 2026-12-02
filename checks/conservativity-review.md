# Definition elimination and the scope of a certificate

Fix a Metamath prefix T. Consider the extension by one fresh formation rule
F and its defining equation D. The claim concerns consequences in the
language of T, including the essential hypotheses and mandatory distinct
variable (DV) conditions of the consequence. An additional independent
axiom about F would be another extension and would need its own argument.
The four explicitly identified foundation forms have separate review status.

## Hypotheses checked by the explorer

| Hypothesis | Evidence |
| --- | --- |
| Stored theorem applications are valid, with their hypotheses and DVs. | Full source proof verification. The report gate also requires grammar verification on the same source. |
| Expressions have unique typed constructions. Setvar substitutions are single variables. Formation rules have floating hypotheses only and no DVs. Each DV of a logical axiom has a setvar endpoint. | Grammar verification and the global checks in `Audit.__init__`. A global failure prevents certification. |
| The left side is one fresh wff or class constructor applied to distinct variable arguments. The RHS is old, and previous axioms do not already use the constructor in their conclusions or essential premises. | Typed equation parsing, flatness, linearity, freshness and recursion checks in `Audit.run`. |
| D has no parameter–parameter DV. Each RHS-only dummy is separated from every other variable of the equation. | The parameter and dummy DV checks in `Audit.run`. |
| Reflexivity, symmetry and transitivity are available for the relevant identity without DV conditions. | Typed contract matching in `Kernel.basic` and the three required contracts in `certify`. |
| A hypothesis-free comparison J fixes all parameters and varies the dummy choices. Its mandatory DVs have a setvar endpoint and a dummy endpoint. | Direct witness matching or generated applications, followed by concrete substitutions, premise and DV checks and replay. The release check independently writes the simultaneous comparison as an ordinary Metamath theorem. |
| Support belongs to the prefix. | Strict statement-order checks on direct witnesses, matched and cached helpers, concrete steps, axiom dependencies and inherited definition interfaces. Each inherited certificate is itself certified. |

## Proof of the elimination claim

1. Expand the finite proof tree of the consequence until its internal
   logical inferences use axioms. At a cited theorem, substitute into its
   proof and replace each essential-hypothesis leaf by the supplied proof.
   Rename its internal variables to new variables of the same sorts before
   substituting. This is well-founded on statement number. The original
   application validates DVs between mandatory substitutions. DVs involving
   a renamed internal variable can be supplied locally because its name
   was chosen outside all substituted expressions. After inlining, retain
   the DV requirements of the surviving axiom steps. Extra DV restrictions
   on the final statement can always be retained. This construction uses
   the stated convention permitting fresh local variables of each sort.

2. In this finite tree, include all substitution values. Assign each distinct
   typed F-subterm its own tuple of private variables of the dummy sorts.
   Distinct tuples are disjoint and avoid all original names. Define expansion
   R recursively on tree height. Variables expand to themselves. Rebuild an
   old constructor on its expanded arguments. Replace F(B) by the RHS with
   expanded arguments R(B) and its assigned tuple z. Proper subterms have
   smaller height, so z is absent from every R(B). Equal occurrences receive
   the same expansion, also in syntax rules with repeated arguments.

3. For an old schema S and typed substitution s, induction on S yields
   R(Ss) = S(Rs) as a typed expression. At a variable this is the definition
   of Rs. At a constructor it follows by rebuilding the identical old rule
   on the induction results. Consequently every expanded old inference has
   precisely its required premises and conclusion. Syntax proofs for its
   substitutions can be rebuilt from the expanded trees and their floating
   hypotheses. For an axiom DV choose its setvar endpoint. Its substituted
   value x is one original variable and expansion leaves it unchanged.
   The variables on the other side after expansion are a subset of the old
   variables together with new private names. Old pairs were legal. For
   each new name u supply (x,u), whose endpoints are distinct and whose
   fresh endpoint cannot occur in the consequence.

4. A defining step with parameters B and actual dummy choices H expands to
   the required identity between E(R(B),z) and E(R(B),R(H)), where E is the
   old RHS. Choose a third tuple w disjoint from all names used so far.
   Instantiate J twice, comparing each endpoint with E(R(B),w). For the first
   application, all prescribed DVs touch z or w. Their names are distinct
   from each other and from R(B). For the second application, a pair touching
   w is fresh. Each remaining pair connects two different actual dummy
   substitutions, or a dummy substitution and an argument. D required
   exactly this separation before expansion, and the setvar-endpoint argument
   in step 3 preserves it. J has no parameter–parameter DV. No application
   requires z to be disjoint from R(H). Reverse the second comparison and
   compose it with the first using the verified DV-free rules. With no
   dummies the required identity follows directly by reflexivity.

5. If J is presented one dummy at a time, choose distinct copies of all
   dummies. At step i of the chain, uniformly rename the first i−1 old
   dummies in proof i to their copies, and use a private namespace for
   intermediate proof variables. Uniform injective renaming preserves
   types, equalities and required DVs. The resulting premise is the previous
   endpoint. Transitivity therefore proves the simultaneous J. Its public
   variables are the fixed parameters, the original dummies and their
   copies. Every added DV between public variables still has a dummy
   endpoint and a setvar endpoint. Internal names may be made fresh each
   time this theorem is used.

6. The end statement and its hypotheses are old, hence expansion fixes
   them. Every newly required pair has a private endpoint, so none changes
   the mandatory DV interface. For a defining axiom with essential
   hypotheses the argument establishes conservativity even for the stronger
   unconditional equation. Each original conditional application can use
   that equation at its original substitution. Using an earlier conditional
   definition as an inference elsewhere still requires its premises or an
   actual unconditional theorem. For a finite sequence of certified
   extensions eliminate in reverse order. Every cited definition edge
   strictly decreases in source order, which makes a cycle impossible.

The proof establishes conservativity relative to the specified earlier
theory. A database report records which definitions meet the criterion and
which require separate review. Native verification of the concrete J
theorems checks the database instances. The general argument above is a
mathematical proof by induction.
