# LG — Graph-Latent Intelligence

A Lean 4 research project investigating whether an autonomous, learning, creative AI agent can be built on a graph-native latent representation instead of a Transformer backend.

This is a proof-first project, not a deployed agent or a benchmark result. All authored source code is Lean 4. Documentation and toolchain metadata are not executable code. No external ML frameworks, LLM calls, or legacy experimental runtime are included.

## Research questions

1. **Existence:** can a graph-native latent machine represent agent state, action-conditioned transitions and observable behavior?
2. **Learning:** under what assumptions can local structural updates preserve existing behavior and transfer experience?
3. **Generation:** can compositions of graph transitions be searched for and verified, including novel programs and hypotheses?
4. **Competition:** what expressivity and resource bounds would be required to match frontier Transformer agents on learning, reasoning, coding and discovery?

Simulation is not efficiency. A finite-state construction establishes representability, not efficient compression or general intelligence. Frontier competitiveness remains an open empirical and theoretical research question.

## Verification

The intended build is `lake build`. The current development environment has no Lean executable and cannot retrieve the toolchain. Proof scripts are therefore not yet kernel-verified. No claim of successful compilation or frontier parity is made.
