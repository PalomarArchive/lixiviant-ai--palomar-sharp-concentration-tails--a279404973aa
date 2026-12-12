# Sharp concentration tails for weakly reversible stochastic reaction networks

Can the exponential-time compact containment of Agazzi, Dembo and Eckmann (Lemma 2.1) be quantified at the Poisson scale for weakly reversible stochastic mass-action networks? Fix such a finite network, positive coefficient intervals, an initial concentration bound C₀ and 0 < ζ < 1. For any supplied marked jump law satisfying the stopped compensation identities and starting with at most C₀V particles, the probability of reaching total count VR by time H is at most min(1, (1+H) exp(−(1−ζ) VR log R)). One radius threshold works for every V ≥ 1 and H ≥ 0. Lean constructs a common factorial test and proves the bound, almost sure nonexplosion and exponential-time containment for consistent stopped prefixes. It also proves a conditional late-window estimate and cut bounds for unit jumps. In a birth–death example the unique normalized solution of the level equations attains the leading exponent at a single stationary observation.

## Scope and assumptions

For Theorem 3.1, Lean constructs a positive test valid at every stock and for every coefficient row in a fixed box. The graph on pairs of hidden complexes and counter values is weakly reversible and the hidden degree is common to every endpoint. For Theorem 2.1 the proof constructs an auxiliary network, bounds the cost of returning to the initial stock, then uses discounted occupation to control a first crossing. For any a,b > 0 it gives one radius with crossing probability at most exp(−bV) through exp(aV) for all V ≥ 1. Section 4 gives the analytic recursion under the block and probability bounds. Section 9 gives conditional cut estimates, a geometric remainder, existence and uniqueness for the adverse level law and uniform stationary tail exponents.

Appendix B specifies the law. For each source below the boundary, label and deterministic interval, stopped counts and integrated actual intensities must be integrable with equal expectations. The labels are nonempty for padding. Constructing the process from a predictable policy, the filtration theory of compensation and the extension to V < 1 are outside Lean. So are the discrete jump budget, the probabilistic late-window comparisons, recovery and anchor arguments, invariant and periodic law identification, sharpness on growing windows, numerical certification, Section 8 and Appendix A. The stationary lower bound concerns one observation.

## Paper to Lean

Every name below is in ReactionNetworks.Tails. The implementation files live in SharpTails.
Read [Challenge.lean](Challenge.lean) for the hypotheses and conclusions and [Solution.lean](Solution.lean) for the proof entry points.

| Paper | Module | Compared theorems |
|---|---|---|
| Theorem 3.1, Sections 5-7 | FiniteTest | `uniform_finite_test` |
| Theorem 2.1, stopped crossing in Section 3 | JumpSharp | `jump_sharp_crossing` |
| Theorem 2.1, crossing and nonexplosion | JumpConsequences | `jump_consequences` |
| Section 4, block recursion | Late | `late_from_blocks` |
| Section 9.2, normalized level law | Normalize | `adverse_law` |
| Section 9.2, unit-jump crossing | Flux | `flux_crossing` |
| Section 9.1, cut bounds | Enclosure | `enclosure_upper`, `enclosure_lower` |
| Section 9.1, stationary remainder | TailRatio | `stationary_majorant` |
| Section 9.2, stationary exponents | Stationary | `flux_sharp_upper`, `flux_sharp_lower` |

## How the crossing bound works

**The common test.** Weak reversibility means that every arrow admits a directed return path.
In the auxiliary graph the arrows are $(a_e,i_e) \to (b_e,j_e)$ with
$|a_e|=|b_e|=p$ and signed counter increment $j_e-i_e$. First choose a tilt interval
$1-\varepsilon_0 < \theta < 1$. For each such $\theta$ and each $r \ge 0$, choose
$X_0$. For each $X \ge X_0$ there is one positive function of hidden stock making
`factorialRow` nonpositive at every stock and for every coefficient row in
$[e^{-r},e^r]$. All labels can be summed because disabled inputs have zero falling factorial.

**The law.** For input $y$ at stock $x$, the intensity is the actual coefficient times
$V^{1-|y|}\prod_i (x_i)_{y_i}$, with falling factorials. The coefficients stay in their
fixed positive intervals and are pathwise integrable on bounded intervals.
`StoppedMassAction` records a measurable finite list of enabled jumps, stopped at the
first hit or the deadline. A jump exactly at the deadline counts. The expectation identity
in Appendix B applies separately on every deterministic interval $(a,b]$ with $0\le a\le b$.
No Markov assumption is needed. `JumpLaw` requires such prefixes of one sequence at every
radius at least one and every nonnegative deadline. The prefix assumptions allow jump times to accumulate.

**The cancellation.** At a hit, a deterministic comparison empties the stock one particle at
a time and rebuilds the initial composition. The net counter gain is the excess count.
Summing over legal deletions gives a factorial in the return estimate. Only the original
process is stopped. Its discounted occupation inequality compares the boundary value to
the initial test value, which is positive and cancels. A single switch accounts for the
factor $1+H$. Letting the radius increase excludes explosion almost surely.

## Other estimates and their inputs

- **Late windows.** For $0<a<b\le 3$ the block estimate halves the missed mass through
  the stated ceiling. The recursion moves from $r$ to $3r/2$ until the prescribed lookback
  covers the end time. Under the polynomial envelope and window comparison in
  `late_from_blocks` this yields the exponent $a$.
- **First passage.** The cut estimates take expected flows or occupations as inputs.
  For the enclosures, the increments $D_n$ are partial weight sums divided by $w_n b_n$.
  The lower bound needs a separate bound on the weighted residual. `stationary_majorant`
  bounds a truncated profile mean for $V\ge 2$, $0\le\delta<1$ and ratio below one at
  the cutoff. The stochastic comparison with survivors is an additional step on paper.
- **One observation.** For the adverse rates, $V\ge 1$ and $0\le\delta\le 1/2$,
  the ratio $(n+1)b_n/d_{n+1}$ lies between $V/2$ and $6V$. Products of successive
  weight ratios are summable after setting $w_0=1$. Normalization gives the unique
  balanced law. Its mass at $\lceil VR\rceil$ alone supplies the matching lower exponent.

## Background

- [Agazzi, Dembo and Eckmann, Lemma 2.1](https://arxiv.org/abs/1701.02126v2) establishes exponential-time containment under a generator hypothesis.
- [Cappelletti and Cuniberti](https://arxiv.org/abs/2611.32819v2) develop the height and preparation argument extended here to signed outputs.
- [Peng, Deng, Zou and Li, Section 8](https://arxiv.org/abs/2611.36789v2) motivates the affine approximation step.

## Build

Use Lean and Mathlib v4.35.0 as pinned. Run the following in a clean checkout.

    lake build
    lake build Challenge
    python scripts/check_palomar_surface.py

Challenge is the statement-only target. Its 11 placeholders are deliberate. Solution and
the proof library build with warnings treated as errors. The checker compares statements and
audits the axioms of Solution. To regenerate the comparison files from the library run
scripts/generate_challenge.py followed by scripts/generate_solution.py using Python 3.

## Authorship and AI use

The author directed the research. OpenAI GPT-6 in Codex assisted with proof development, Lean formalization, numerical checks and manuscript preparation. Self-assessed against the manuscript and checked locally with Lean. No independent human statement review or peer review is claimed.

Code and formal proofs are licensed under Apache-2.0.
