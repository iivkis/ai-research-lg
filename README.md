# LG — Graph-Latent Intelligence

A Lean 4, proof-first investigation of a non-Transformer backend for autonomous agents that learn, reason, create programs and investigate new ideas.

**Status:** formal research foundation; not a trained agent, not a benchmark result. Proof scripts have been authored but have not yet been checked by the Lean kernel in this environment.

## Research program

| Question | Formal module | Scope |
| --- | --- | --- |
| Graph-native state and local computation | `LG.Latent` | Predicate patterns, labelled adjacency, refinement by finite frontiers, composition, edge-visit bound |
| Existence and expressivity | `LG.Simulation` | Constructive finite-state controller simulation and observable behavior equivalence |
| Learning and transfer | `LG.Learning` | Local deterministic observation, preservation of unrelated rows, one-shot transfer under a shared skill factorization, ambiguity counterexample |
| Generation and discovery | `LG.Discovery` | Enumeration of action sequences, graph-guided bounded search with soundness and completeness relative to exact reachability |
| Competition | `LG.Comparison` | Matched evaluation contract, conditional local-work bound, behavioral score equality |

The central constructive statement is `LG.finite_agent_exists`: a deterministic controller with a finite state cover has a graph realization with two vertices per listed state and exact behavior over all finite observation histories. For finite input alphabets its adjacency rows can be tabulated. The construction may require exponentially many states; it does not establish compression, useful semantic representations, efficient training, or frontier parity.

A bounded finite-precision Transformer controller can be treated as a finite-state machine when its context, external memory, and other relevant state are bounded and its choices are deterministic. This is a mathematical reduction, not a measured comparison with any deployed model.

## Open research obligations

- Learned distributed codes with nontrivial capacity and collision bounds.
- Stable structural plasticity, compact graph representation and end-to-end resource accounting.
- Transfer and continual learning beyond the explicitly shared transition model.
- Generative program and theorem discovery with typed semantics, verification and search efficiency.
- Expressivity and simulation with unbounded resources, if required.
- Matched empirical evaluation on novel tasks against actual frontier agents.

The predicate `LG.FrontierParity` specifies a goal and is deliberately not asserted as a theorem. An edge count is not total inference cost. No empirical measurement is fabricated.

## Build

Install the pinned Lean toolchain using elan, then run:

```sh
lake build
```

All authored source is Lean 4. The project uses only Lean's standard library. There are no legacy runtime prototypes, external LLM calls, Python modules, unfinished proof placeholders or custom axioms. The build metadata and this README are not executable research code.

The current development environment has no Lean executable and cannot retrieve the toolchain. Until a successful build, treat all proof scripts as unverified. A proof of existence is not a proof of competitiveness.
