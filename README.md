# applied-theorems

Lean 4 proofs of theorems from biology, control, information theory, physics and learning.
Everything compiles against Mathlib v4.34.1 without `sorry` and uses only Lean's three standard axioms.

## Main result: the maximum number of peaks in NK fitness landscapes

[`NKLandscape.lean`](AppliedTheorems/NKLandscape.lean)

The NK model (Kauffman and Levin) builds a random fitness landscape on `N` genes from contributions that
each depend on `K+1` genes. How many local peaks can such a landscape have on average? The theorem:

> For every choice of which genes interact, and every law of the contributions, the expected number of
> strict local maxima is at most `2^N (K+2)^(-N/(K+1))`. If `K+1` divides `N`, disjoint blocks of `K+1`
> genes attain this for every atomless law.

The file proves it for any number `a` of alleles per gene and for a separate law for every contribution:
at most `a^N ((a-1)m+1)^(-N/m)` with `m = K+1`. The statement above is the case `a = 2`.

This was a conjecture. As far as we could find, it had not been proved before:

- Schmiegelt and Krug (2014, [arXiv:1306.1938](https://arxiv.org/abs/1306.1938)) suggested it for the growth
  rate as `N → ∞`. Hwang, Schmiegelt, Ferretti and Krug (2018,
  [arXiv:1708.06556](https://arxiv.org/abs/1708.06556)) listed it as a question for future work.
- Schmiegelt's [dissertation](https://kups.ub.uni-koeln.de/64747/) says: "I am not aware of any proof of this."
- Krug and Oros (2024, [arXiv:2311.17432](https://arxiv.org/abs/2311.17432)) state it for finite `N`: their
  formula (33) "has been conjectured to constitute an upper bound for general interaction structures". With
  `k = K+1` that formula is the bound above.

For adjacent neighbourhoods Limic and Pemantle (2004, [arXiv:math/0308282](https://arxiv.org/abs/math/0308282))
had already proved the leading order for large `K`. If you know an earlier proof of the general bound, please
open an issue.

The proof is short. Condition on the contributions at a fixed string. The events "this mutation lowers
the fitness" become independent, each contribution matters for at most `K+1` genes, and Finner's
generalisation of Hölder's inequality does the rest. The details are at the top of the file.

Limits: at most `K+1` genes in every contribution, so structures where only the average size is fixed are
not covered. "Strict" matters: with a constant law every string is a weak maximum.

## The other files

Known mathematics, or small observations about it. For the ones marked (*) we searched and found no
earlier Lean version. Tell us if there is one.

| File | Statement |
|---|---|
| `BodeEntropy` (*) | Bode's sensitivity integral in discrete time as a difference of Gaussian entropy rates |
| `CrossLearning` (*) | Cross's learning rule with one learner stays close to the replicator equation for small steps |
| `DelayEmbedding` | Delay embedding for compact invariant sets, in the style of Takens and of Sauer, Yorke and Casdagli |
| `HadwigerBoxes` (*) | Hadwiger's theorem for boxes, not for general convex bodies |
| `HardyObstruction` (*) | The Hardy state is non-local although its cohomological obstruction vanishes |
| `HeavyTailWigner` (*) | A heavy-tailed Wigner matrix without a semicircle limit under any scaling |
| `LogSobolevDecay` | A log-Sobolev inequality gives exponential entropy decay for finite reversible chains |
| `LogisticControl` (*) | Small parameter changes steer the logistic map to any periodic orbit |
| `NormsIndependent` (*) | Four measures of transient growth, none a function of another |
| `QuestionOrder` (*) | Order effects of two yes/no questions as projections, and the QQ equality |
| `QuickestDetection` (*) | Shiryaev's threshold rule is optimal, finite horizon and finite alphabet |
| `ReplicatorLotkaVolterra` | Hofbauer's correspondence between the replicator and Lotka-Volterra equations |
| `SmallWorld` (*) | Kleinberg's small-world grid: greedy routing is fast only for exponent 2 |
| `TurboBeliefPropagation` (*) | The turbo decoder is belief propagation, message by message |

Each file starts with what exactly is proved and what is not. Please read that part before citing a file:
several statements are special cases of the theorem whose name they carry.

## How this was made

Definitions, statements and proofs were written by Claude (Anthropic) with Lean checking every step, and
the statements were read by separate model instances looking for gaps between the words and the formal
version. No human expert has reviewed them. Lean guarantees that the theorems follow from the
definitions. Whether the definitions say what the words say is for the reader to judge, and corrections
are welcome.

## Build

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```
