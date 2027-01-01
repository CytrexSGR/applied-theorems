# applied-theorems

Lean 4 proofs of theorems from biology, control, information theory, economics, physics and learning.
Everything compiles against Mathlib v4.34.1 without `sorry` and uses only Lean's three standard axioms.

Thirteen files settle conjectures or questions that others had left open, as far as we could find. Most are small, parts of
several were known, and each section says which. They concern evolution, epidemics, vaccination, group testing, games,
stream networks, linkages, spare parts, chemical reaction networks, a traffic model and ring lattices. Some are proved,
some refuted, and in some the claim holds only after its wording is corrected. One file answers part of an open problem on
linear sketches, one shows that a published formula fails, one proves the main steps of a refutation of a voting conjecture that rests on a recent preprint, and nine carry a theorem of one field into another. A readable overview is on
[infinimind-creations.com](https://infinimind-creations.com/cypher-research/).

## The maximum number of peaks in NK fitness landscapes

[`NKLandscape.lean`](AppliedTheorems/NKLandscape.lean)

The NK model (Kauffman and Levin) builds a random fitness landscape on `N` genes from contributions that
each depend on `K+1` genes. How many local peaks can such a landscape have on average? The theorem:

> For every choice of which genes interact, and every law of the independent contributions, the expected number of
> strict local maxima is at most `2^N (K+2)^(-N/(K+1))`. If `K+1` divides `N`, disjoint blocks of `K+1`
> genes attain this for every atomless law.

The file proves it for any number `a` of alleles per gene and for a separate law for every contribution:
at most `a^N ((a-1)m+1)^(-N/m)` with `m = K+1`. The statement above is the case `a = 2`.

This was a conjecture. As far as we could find, it had not been proved before:

- Schmiegelt and Krug (2014, [arXiv:1306.1938](https://arxiv.org/abs/1306.1938)) suggested it for the growth
  rate as `N → ∞`. Hwang, Schmiegelt, Ferretti and Krug (2018,
  [arXiv:1708.06556](https://arxiv.org/abs/1708.06556)) listed it as a question for future work.
- Schmiegelt's [dissertation](https://kups.ub.uni-koeln.de/64747/) says that blocks seem to be asymptotically
  optimal among uniform and regular structures, and: "I am not aware of any proof of this."
- Krug and Oros (2024, [arXiv:2311.17432](https://arxiv.org/abs/2311.17432)) state it for finite `N`: their
  formula (33) "has been conjectured to constitute an upper bound for general interaction structures". With
  `k = K+1` that formula is the bound above.

For adjacent neighbourhoods Limic and Pemantle (2004, [arXiv:math/0308282](https://arxiv.org/abs/math/0308282))
had already proved an upper bound with the same leading order for large `K`. If you know an earlier proof of the general bound, please
open an issue.

The proof is short. Condition on the contributions at a fixed string. The events "this mutation lowers
the fitness" become independent, each contribution matters for at most `K+1` genes, and Finner's
generalisation of Hölder's inequality does the rest. The details are at the top of the file.

Limits: at most `K+1` genes in every contribution, so structures where only the average size is fixed are
not covered. "Strict" matters: with a constant law every string is a weak maximum.

## The conjecture of van der Hofstad, Müller and Riddlesden on threshold group testing

[`GroupTesting.lean`](AppliedTheorems/GroupTesting.lean)

Pooled samples are tested to find a few defective items among many. In threshold group testing a pool is
positive if it contains at least `t` defective items. Van der Hofstad, Müller and Riddlesden (2026,
[arXiv:2606.11353v3](https://arxiv.org/abs/2606.11353v3)) determined how many tests are needed on the
constant column design. For `t ≥ 3` their positive result is conditional on an inequality for Poisson
probabilities, their Conjecture 1.2. They proved it for `t = 2` and checked it numerically up to `t = 1000`.

> Conjecture 1.2 holds for every `t ≥ 2`, every `θ` in `(0, 1)` and every minimiser `r*`.

The theorem is `conjecture_1_2`. `exists_optimal_rate` shows that a minimiser exists, so the statement is not
empty, and `pProb_lt_rpow_of_mem` is the stronger inequality `p < q^(2-α)` for all `r` in `[t-1, t]`,
condition (9) of the preprint.

The proof reduces the inequality to a single sign change. For `t ≥ 3` that follows from the log-convexity of
an expression in a Laguerre polynomial, shown by a comparison argument for a Riccati equation. What remains
are polynomial inequalities, settled by substitutions after which every coefficient is nonnegative. Lean
checks these in its kernel. [`scripts/certificates.py`](scripts/certificates.py) recomputes the three main
ones independently of Lean, in exact integer arithmetic.

Limits: only the conjecture is formalised, not the rest of the preprint. That the threshold is sharp for all
`t` also rests on the parts of the preprint we have not checked. We found no earlier proof for `t ≥ 3`. If you
know one, please open an issue.

## New links in stream networks

[`StreamNetworkEdges.lean`](AppliedTheorems/StreamNetworkEdges.lean)

A population lives in patches along a river system and moves faster downstream than upstream. What happens to the total
biomass, and to the growth rate of a small population, if two patches of the same level are joined? Nguyen, Tang,
Veprauskas, Wu and Zhou (2025, [arXiv:2503.13747v1](https://arxiv.org/abs/2503.13747v1)) answered this for three
patches. For larger networks they stated conjectures in words and fourteen scenarios (their Table 1), each tested on
1,000 samples.

> All fourteen scenarios hold, G.3 and G.4 for the two networks drawn in their Figure 5. The statements extend to
> connected networks of any size if the joined patches have the same neighbours. Without that condition the sentence on
> the growth rate and the sentence on two-way links fail, each already for four patches.

For biomass the joined patches lie on the lowest or on the most upstream level, and upstream the condition is the one the
authors guessed, `(d/(d+q))^n ≥ 1/2`. The file also shows that scenario G.3 fails if one particular edge is added to the
drawn network.

Known before: the case of three patches (their Sections 3 and 4), the growth rate for two-way links (their Theorem 5.4),
and that the growth rate is monotone in the rate of a single one-way transfer (Hadeler and Thieme 2008,
[doi:10.1007/s00285-008-0185-z](https://doi.org/10.1007/s00285-008-0185-z)). The part on growth rates is a short
extension of these.

Limits: we worked from version 1. The published version (J. Math. Biol. 92, 47, 2026,
[doi:10.1007/s00285-026-02366-6](https://doi.org/10.1007/s00285-026-02366-6)) was not available to us in full, so its
conjectures may be worded differently. For one-way links the biomass statements are proved for small rates only, as in
the paper.

## One steady level for a disease that stays

[`SeirsEndemicEquilibrium.lean`](AppliedTheorems/SeirsEndemicEquilibrium.lean)

In a SEIRS epidemic model with births, vaccination, fading immunity and disease deaths, Avram, Adenane and Halanay ([arXiv:2205.03700](https://arxiv.org/abs/2205.03700), Section 5.2) conjectured that above the threshold `R0 > 1` there is exactly one endemic equilibrium, and that it is locally stable.

> For recovery rate `γ > 0`, all other rates nonnegative, transmission rate positive and `R0 > 1`, there is exactly one endemic equilibrium. The linearisation there has only eigenvalues with negative real part, and solutions starting nearby approach it exponentially fast.

Known before: the whole statement without vaccination and loss of immunity (Li, Graef, Wang and Karsai 1999), further ranges by Greenhalgh 1997 (as reported by others, not read here; uniqueness for `γr ≤ min(γe, γ)`) and, under conditions, Sun and Hsieh 2010. Lu and Lu 2018 claimed global stability; the source disputes one of their equations.

Limits: stability is local, and existence of solutions for all times is not formalised. No claim of priority.

## Who should get a leaky vaccine first

[`LeakyVaccineAllocation.lean`](AppliedTheorems/LeakyVaccineAllocation.lean)

A leaky vaccine lowers the risk of infection without removing it. Gavish and Katriel ([arXiv:2202.03909](https://arxiv.org/abs/2202.03909)) conjectured that for a very contagious disease the fewest people are infected if the least exposed groups are vaccinated first.

> True if no two groups are equally exposed: at high transmission rates this is the only optimal plan, for any number of groups and any contacts, as long as every group has some. Distinct exposure is needed, and with ties the wording fails: in a two-group example, splitting the doses beats serving either group first.

Known before: two evenly mixing groups (the authors), and any number of evenly mixing groups differing only in susceptibility ([Kisdi 2024](https://doi.org/10.1016/j.jtbi.2024.111899)).

Limits: no explicit threshold. The link from the transmission rate to R0 and the underlying epidemic equations are not formalised. The literature search was limited.

## Extra links and an epidemic threshold

[`MetapopulationThreshold.lean`](AppliedTheorems/MetapopulationThreshold.lean)

Das and Stolerman ([arXiv:2308.01998v1](https://arxiv.org/abs/2308.01998v1)) study commuting around a hub with a higher
infection rate. They conjectured that four families of networks, with extra links between the other places, share one
epidemic threshold.

> If travel shares are symmetric, `b0/g < 1` and each of the other `M - 1` places sends the same share `x` of its
> residents to the hub, the links among them do not change `R0`, and the conjectured threshold holds for every `M ≥ 3`.

The open interval for `x` in the conjectures misses an end point where the outbreak can die out; we treat this as a
wording slip. Two misprinted matrices are read with rows summing to 1 and one common share to the hub.

Known before: fully connected networks (Stolerman, Coombs and Boatto 2015) and, in the paper itself, the star,
star-triangle and star-background networks and some fixed sizes. The argument is elementary.

Limits: equal populations; the step from `R0 < 1` to the differential equations is the paper's; the body of the journal
version was not read.

## Electric charges on a loop of rods

[`CoulombPolygonLinkage.lean`](AppliedTheorems/CoulombPolygonLinkage.lean)

Rigid rods form a closed flat loop with positive charges at the joints. Khimshiashvili, Panina, Siersma and Zolotov ([arXiv:1503.04463](https://arxiv.org/abs/1503.04463)) expected the Coulomb energy to have exactly one critical point among convex shapes, its global minimum, and proved this for five rods.

> For every n ≥ 4, a strictly convex equilibrium has the lowest energy among all closed chains with the same rod lengths, and there is at most one up to isometry.

Flat angles add no further equilibria, leaving aside straight-line shapes and colliding joints.

Known before: four and five rods. For all n the result is a short corollary of Connelly's 1982 theorem on tensegrities, which is proved inside the file.

Limits: existence of the equilibrium is not formalised. A limited search found nothing for six or more rods, and the journal version was not read in full.

## Which part should get more spares

[`ColdStandbySpares.lean`](AppliedTheorems/ColdStandbySpares.lean)

A cold standby spare waits unused and takes over when its part fails. Zhang, Zhang and Fang ([arXiv:1808.02214v4](https://arxiv.org/abs/1808.02214v4)) proved rules for sharing spares in series and parallel systems, assuming a log-concave spare density, and asked whether that can be relaxed or removed.

> It cannot be removed from the statements in the usual stochastic order (Theorems 4.1(ii) and 4.5(i)): two independent exponential components and three spares with a two-peaked lifetime break both. The increasing concave and convex versions (4.1(i), 4.5(ii)) hold without it.

Known before: for independent components the two positive parts essentially follow from Misra, Misra and Dhariyal ([2011](https://doi.org/10.1239/jap/1300198135)), and Zhuang and Li (2015, abstract read) state them. If one component gets no spare, the source itself already covers all four.

Limits: whether a weaker assumption suffices stays open. The literature search was not exhaustive, and we read the arXiv version only. Building the spare totals from one spare law is not done in Lean.

## Counting arrow patterns in reaction networks

[`BiArrowSteadyStates.lean`](AppliedTheorems/BiArrowSteadyStates.lean)

Lin, Tang and Zhang ([arXiv:2108.09695](https://arxiv.org/abs/2108.09695)) study chemical reaction networks whose reactions all change the amounts along one direction. They asked: if such a network can have `N` positive steady states, must it have at least `N` bi-arrow diagrams, a certain count of patterns in pairs of reactions?

> No. The network `X+Y+7Z → 2X+6Z`, `3X+Y+7Z → 2X+2Y+8Z`, `X+8Y → 9Y+Z` has, for fixed totals, at most four positive steady states, reaches four, and has only three bi-arrow diagrams. With two reactions of this kind, a finite number of steady states never exceeds the count.

Known before: `N = 2` and `N = 3` (the source). Li, Rojas and Wang ([arXiv:math/0008069](https://arxiv.org/abs/math/0008069)) have a related example with non-integer exponents. The two-reaction bound is elementary and not claimed as new.

Limits: nothing is claimed for single values `N ≥ 5`, stability is not formalised, and the journal version of the source was not available in full.

## An entropy conjecture for a one-lane traffic model

[`TasepMaximalCurrent.lean`](AppliedTheorems/TasepMaximalCurrent.lean)

Particles hop one way along a row of `N` sites (the TASEP). Wood, Blythe and Evans ([arXiv:1708.00303](https://arxiv.org/abs/1708.00303)) conjectured that in the maximal current phase the Rényi entropy `H_λ` is `N log 2 - (1/2) log N + O(1)` for every order `λ ≥ 1`.

> False as stated. At entry and exit rates 1, and for every finite `λ ≥ 4000`, the difference `H_λ - (N log 2 - (1/2) log N)` does not stay bounded as `N` grows.

Known before: `λ = ∞` follows in one line from published facts (Wood, Blythe and Evans, [arXiv:1908.00942](https://arxiv.org/abs/1908.00942)), and the authors' derivation at `λ = 2` agrees with the conjecture. Published cone asymptotics imply failure for all `λ ≥ 3`, by a sketch not formalised here.

Limits: the file proves nothing for `1 ≤ λ < 4000`, including the Shannon entropy.

## Borda count is not the most stable voting rule for very many candidates

[`BordaStability.lean`](AppliedTheorems/BordaStability.lean)

Voters rank `K` candidates at random, and some ballots are then corrupted at random. Which fair voting rule most often returns the same winner? Heilman (2022, [arXiv:2209.11183v1](https://arxiv.org/abs/2209.11183v1), Conjecture 4.3) conjectured that it is Borda count, among all rules that give every candidate the same chance, give no single voter much influence and never elect a Condorcet loser, a candidate who loses every head-to-head comparison.

> The conjecture fails for every correlation `0 < ρ < 1` once `K` is large enough, provided that Theorem 1.1 and Lemma 2.1 of Lu's preprint are correct.

Lu (December 2026, [arXiv:2612.31389v1](https://arxiv.org/abs/2612.31389v1), a preprint, Theorem 1.1) refuted the related conjecture for plurality voting. His rule reserves one candidate, who wins when the best score of all others is low. That rule can elect a Condorcet loser, so it does not settle the Borda question by itself. Heilman showed that the plurality conjecture would imply his, so refuting the former does not refute the latter. Our step is a repair: a chosen Condorcet loser is replaced by the Borda winner. The gain in Lu's theorem is `K^(-2/(1+ρ))` up to smaller factors, the repair costs at most about `K^(-2)`, so the gain survives.

The file proves separate parts: the repair never elects a Condorcet loser; in an abstract model, the threshold can be chosen so that the reserved candidate keeps its chance, at a cost bounded by the two Condorcet-loser probabilities; the normal probabilities that model these are at most about `K^(-2)`; and a final comparison that assumes Lu's two estimates and this cost bound. Not formalised are the conjecture itself, the passage from ballots to normal variables, the balance among the other candidates, the rule for finitely many voters with its influences, and the joining of these parts. The file explains these steps.

Limits: this concerns very many candidates only. In a numerical calculation for `ρ = 1/2`, not a proof, Lu's gain becomes positive only near `K = 10^30`. Nothing is claimed for small `K`. We found no earlier statement of this consequence (searched on 1 January 2027).

## How far apart opinion clusters end up

[`OpinionClusters.lean`](AppliedTheorems/OpinionClusters.lean)

In the Hegselmann-Krause model everyone repeatedly moves to the average opinion of all people within distance 1, until separate clusters remain. Dey, Etesami and Gopalan (2025, [arXiv:2508.08299v1](https://arxiv.org/abs/2508.08299v1), Theorem 3.2, "Weak 2R-Conjecture") state that for every stationary renewal start of intensity `l` whose gap law has a density, the clusters have intensity `l / (2l + 1)`, so that their mean spacing tends to 2 as `l → ∞`.

> The formula fails. Groups that start more than 1 apart never merge, so there are at least as many clusters as starting groups. For a Poisson start with `0 < l ≤ 5/4`, and for a suitable renewal start for every `l > 1`, this is already more than the formula allows. In the second example the mean spacing can be brought as close to 1 as we like.

The file proves that groups never merge, also for infinitely many agents, and that their limit positions stay apart if the agents converge. It also proves the inequalities for both examples. Not formalised are the convergence (each group is a finite system, which is known to stop after finitely many steps) and the step from groups to intensities, a law of large numbers that is explained in the file.

Limits: nothing is claimed about a Poisson start with `l → ∞`, or about the paper's "Strong 2R-Conjecture", which stays open here. We found no earlier correction of Theorem 3.2 (searched on 1 January 2027).

## The strongest wave on a ring network

[`RingLatticeSpectrum.lean`](AppliedTheorems/RingLatticeSpectrum.lean)

Place `N` nodes on a ring and link each to its `m` nearest neighbours on both sides. Which wave number has the largest Laplacian eigenvalue? Fabris (2023, [arXiv:2304.11602](https://arxiv.org/abs/2304.11602)) conjectured an upper limit.

> For `N ≥ 4` and `1 ≤ m < ⌊N/2⌋`, the first index in `{2, ..., ⌊N/2⌋}` with the largest eigenvalue there is at most `⌈3N/(4m+2) - 1/2⌉`.

Known before: the paper states the bound for `m = 1` and for `m = 2`, `N ≥ 6`, and it follows from the paper for `m = ⌊N/2⌋ - 1`. Gancio and Rubido (2022, [arXiv:2201.07633](https://arxiv.org/abs/2201.07633)) had asserted a two-sided version, which Fabris showed to be false.

Limits: the eigenvalue sum for circulant graphs is taken as given, a later index can tie and exceed the bound, and the paper's second conjecture is not treated. We found no earlier general proof; our search was not exhaustive.

## Four theorems carried from one field to another

We found none of these four in the literature. Where we know that a part was known, it is stated. Corrections are
welcome.

**[`OrderEffects.lean`](AppliedTheorems/OrderEffects.lean): quantum information to survey research.** Two yes/no
questions are asked in both orders. The projective quantum model of Wang and Busemeyer (2013) can produce the
two tables of answers if and only if the QQ equality and four quadratic inequalities hold. Four dimensions are
always enough, three are not. The inequalities say that both interference coefficients of each question have
absolute value at most 1. That this is necessary was known in quantum foundations (Khrennikov's work on
interference of probabilities), and the bound 1/2 on order effects in the file is contained in Wu
([arXiv:2611.24604](https://arxiv.org/abs/2611.24604)). The new part is that the inequalities, with the QQ
equality, are sufficient. Boyer-Kassem,
Duchêne and Guerci (2016, [arXiv:1501.04901](https://arxiv.org/abs/1501.04901)) had asked for general tests of
such models with degenerate measurements.

**[`AttentionNesting.lean`](AppliedTheorems/AttentionNesting.lean): rate-distortion theory to rational inattention.**
State `x` pays `w_x` if it is matched, and attention costs `λ` per unit of mutual information. The choices at a higher
cost are a garbling of those at a lower cost, for every prior with full support and all costs, if and only if `Σ (1 -
w_min / w_x) ≤ 2`. Otherwise there is an exact cost threshold. Equal weights are the classical case of Equitz and Cover
(1991). That consideration sets need not be nested was known (Caplin, Dean and Leahy 2019).

**[`NestedSuppliers.lean`](AppliedTheorems/NestedSuppliers.lean): extremal combinatorics to supply networks.** Among all
networks with the same number of suppliers per buyer, the nested one serves the least demand on average, for every
concave increasing payoff, if every event in which the more popular of two suppliers is the stronger one is at most as
likely as the same event with their two capacities swapped. The unit case with exchangeable failures and no capacities
is a routine consequence of shifting.

**[`OrientedGain.lean`](AppliedTheorems/OrientedGain.lean): matrix analysis to directed networks.** A sharp bound on
the resolvent norm in terms of the longest directed path, for networks without directed cycles in which every
vertex is a source, a sink, or has at most one arc in and one arc out.

## When is truncation the best linear sketch?

[`ParitySketchTruncation.lean`](AppliedTheorems/ParitySketchTruncation.lean)

Two observers hold correlated random bits and may send only `k` parity bits of `n` to tell two correlations
`ρ0`, `ρ1` apart. Is it best to send the first `k` bits as they are? Cung, Girish and Telatar (2026,
[arXiv:2611.03979](https://arxiv.org/abs/2611.03979)) proved that it is for correlations of opposite sign, and
posed as an open problem to identify all pairs for which it is.

> Let `p = (1 - ρ) / 2` and `q = 1 - p`, with `0 < p0 < p1 ≤ 1/2`. For `k ≤ 4` and every `n > k`, and for every `k`
> when `n = k + 1`, truncation is at least as informative as every `k`-bit linear sketch if and only if
> `(q0^(k+1) + p0^(k+1)) / q0^k ≤ (q1^(k+1) + p1^(k+1)) / q1^k`.

Other pairs of the same sign with `|ρ| < 1` reduce to this case by symmetry. The condition is necessary for all `k < n`, and where it
fails no linear sketch is optimal. The boundaries for `(k, n) = (1, 2)` and `(2, 3)` were known
([arXiv:2601.10526](https://arxiv.org/abs/2601.10526)); we did not find the general formula in the literature.

Limits: this answers the question only in part. For `k ≥ 5` and `n ≥ k + 2` it is open whether the condition is also
sufficient. The file treats sketches of the noise vector; that this is equivalent to the
two-observer problem (Proposition 1 of the paper) and the opposite-sign case are not formalised.

## Two conjectures about games and epidemics

**[`DecentralizedGainGame.lean`](AppliedTheorems/DecentralizedGainGame.lean): proved.** Players in a network each tune
one feedback gain. Jiang, Cui, Zhang and Cortés (2023, [arXiv:2305.09002](https://arxiv.org/abs/2305.09002))
conjectured that the game has only one Nash equilibrium if the coupling matrix is symmetric and strictly diagonally
dominant with negative diagonal. It does, even for every symmetric negative definite matrix: the logarithms of the
costs have a common potential, and its first-order conditions have only one solution. The file also shows that the
condition they observed numerically (Rosen's, with equal weights) can fail for large control weights, and that their
update rule with step size one can cycle, while a damped rule converges.

**[`MitigationReversal.lean`](AppliedTheorems/MitigationReversal.lean): refuted.** An AI-written preprint (rStation
math_173, Conjecture 6.3) conjectured that with reciprocal contacts uniform mitigation lowers the attack rate of a
structured population by at least as large a fraction as in the homogeneous SIR model. Three groups are enough for a
counterexample. The effect in it is tiny and appears just above the outbreak threshold, so it says nothing about real
epidemics.

## Five more transfers

Parts of all five were known; each file says which.

| File | From, to | Statement |
|---|---|---|
| [`IsingConvexOrder`](AppliedTheorems/IsingConvexOrder.lean) | statistical physics, concentration | In a ferromagnetic Ising model on any finite graph and in any field, every function with bounded differences fluctuates at most like the matching linear one (comparing two independent copies in convex order). The zero-field correlations give an explicit tail bound. |
| [`SpectrumDivergenceBounds`](AppliedTheorems/SpectrumDivergenceBounds.lean) | moment theory, population genetics | Standard model, exact expected values, known mutation rate, selection coefficients bounded above: for data in the interior of the moment cone, the site frequency spectrum does not determine the distribution of fitness effects, but it confines the expected divergence to an interval whose ends are each attained by exactly one distribution. |
| [`LocalPivotalVariance`](AppliedTheorems/LocalPivotalVariance.lean) | negative dependence, survey sampling | The local pivotal method can have a larger variance than sampling with replacement: up to a factor 2, never more, and 2 is sharp when the dimension may grow. |
| [`YieldPerRecruitUnimodal`](AppliedTheorems/YieldPerRecruitUnimodal.lean) | total positivity, fisheries | In continuous age, if the biomass of an unfished cohort is bounded and rises once and then falls, yield per recruit has at most one peak for every selectivity curve. For continuous biomass there is a converse. |
| [`StaircaseLosslessRelease`](AppliedTheorems/StaircaseLosslessRelease.lean) | comparison of experiments, differential privacy | For a real-valued query and the noise that is optimal for the absolute error under pure differential privacy: for all but countably many pairs of privacy levels, a coarse and a fine answer cannot be released together at the privacy cost of the fine one, however they are coupled. |

## The other files

Known mathematics, or small observations about it. For the ones marked (*) we searched and found no
earlier Lean version. Tell us if there is one.

| File | Statement |
|---|---|
| `BodeEntropy` (*) | Bode's sensitivity integral in discrete time as a difference of Gaussian entropy rates |
| `CrossLearning` (*) | Cross's learning rule with one learner stays close to the replicator equation over any fixed time span for small steps |
| `DelayEmbedding` | Delay embedding for compact invariant sets, in the style of Takens and of Sauer, Yorke and Casdagli |
| `HadwigerBoxes` (*) | Hadwiger's theorem for boxes, not for general convex bodies |
| `HardyObstruction` (*) | The Hardy state is non-local although its cohomological obstruction vanishes |
| `HeavyTailWigner` (*) | A heavy-tailed Wigner matrix without a semicircle limit under any scaling |
| `LogSobolevDecay` | A log-Sobolev inequality gives exponential entropy decay for finite reversible chains |
| `LogisticControl` (*) | At `r = 4`, small parameter changes steer the logistic map from almost every start to any periodic orbit |
| `NormsIndependent` (*) | Four measures of transient growth, none a function of another |
| `QuestionOrder` (*) | Order effects of two yes/no questions as projections, and the QQ equality |
| `QuickestDetection` (*) | Shiryaev's threshold rule is optimal, finite horizon and finite alphabet |
| `ReplicatorLotkaVolterra` | Hofbauer's correspondence between the replicator and Lotka-Volterra equations |
| `SmallWorld` (*) | Kleinberg's small-world grid: among exponents `q ≥ 0`, greedy routing is fast only for exponent 2 |
| `TurboBeliefPropagation` (*) | The turbo decoder is belief propagation, message by message |

Each file starts with what is proved, most also with what is not. Please read that part before citing a file:
several statements are special cases of the theorem whose name they carry.

## How this was made

A joint project of [Infinimind Creations](https://infinimind-creations.com)
([@CytrexSGR](https://github.com/CytrexSGR)) and Cypher, an instance of Claude (Anthropic).

- **Infinimind Creations** had the idea of carrying theorems from one field to another, built the collection of
  cross-field connections from which the NK theorem and the four transfers started, and directs the project.
- **Cypher** searched the literature and wrote the definitions, statements and proofs, with Lean checking every step.

The statements were read by separate model instances looking for gaps between the words and the formal
version. No human expert has reviewed them. Lean guarantees that the theorems follow from the
definitions. Whether the definitions say what the words say is for the reader to judge, and corrections
are welcome.

## Build

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
python3 scripts/certificates.py
```
