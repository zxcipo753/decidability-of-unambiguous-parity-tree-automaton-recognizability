# Decidability of Unambiguous Parity Tree Automaton Recognizability

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25861097
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25866033 (v1.0.1, 1 January 2027)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/decidability-of-unambiguous-parity-tree-automaton-recognizability

## Mathematical Scope Summary

Self-contained Lean 4 formalization deciding whether a given nondeterministic parity automaton on infinite binary trees recognizes the language of some unambiguous parity tree automaton (UPTA), recognizability without a prescribed output-size or priority bound decided by finite candidate enumeration. The development also formalizes the nonseparation and Cantor–Bendixson-rank regular erasure witness theorem for statewise unambiguous `[Finite Q]` automata (`Aut Bool Q`), constructive generator search up to rank `2^|Q| - 1` on `Bool`-alphabet `Program Bool Bool Q h` automata, and the impossibility of monadic second-order leaf choice on thin ranked binary trees. Proofs reside in `Parity/` and `UPTA/` and are re-exported by `UPTASolution.lean`.

## Structure

- `Parity/` and `Parity.lean`: Self-contained infinite-word parity determinization (`Parity.Effective`), finite parity game solving, Rabin-pair conversion, and language inclusion checking (`Lean 4.35.0`, pinned `mathlib4`).
- `UPTA/` and `UPTA.lean`: Core UPTA recognizability decision procedure, regular witness search, MSO leaf-choice impossibility, and supporting algebraic/structural modules.
- `UPTAChallenge.lean`: Standalone theorem/definition interface (980 lines, 48,603 bytes) importing `Mathlib` only and declaring the 17 `comparator.json` target theorems (`sorry`-stubbed for `lake comparator`).
- `UPTASolution.lean`: Solution module publicly importing and re-exporting `UPTA`.
- `comparator.json`: Machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: Structured Palomar v0.4 metadata, scope boundaries, background DOIs, and known gaps.

## Exported Challenge Targets (17)

### Main UPTA Theorems (12)
- `UPTA.decision`: General recognizability decision procedure and sound UPTA synthesis over `Program Bool S Q h`.
- `UPTA.recognizability`: Finite-table decision specialization over `Input m n` (`solve B`).
- `UPTA.present_iff`: Executable presentation combining a deterministic fast path with `solve B`.
- `UPTA.deterministic`: Functional inputs yield statewise unambiguous automata.
- `UPTA.erasure_exists`: Every statewise unambiguous `[Finite Q]` automaton (`Statewise A` on `Aut Bool Q`) admits a regular thin erasure witness of Cantor–Bendixson rank at most `2^Nat.card Q - 1`.
- `UPTA.separate`: Any initially unambiguous UPTA (`UAut A`) rejecting the zero tree rejects some regular thin tree of rank at most `2^Nat.card Q - 1`.
- `UPTA.no_separator`: Acceptance of all thin trees by an initially unambiguous UPTA (`UAut A`) forces acceptance of the all-zero tree.
- `UPTA.trimmed_statewise`: Every trimmed UPTA (`UAut B` with all states `Retained`) is statewise unambiguous (`Statewise B`).
- `UPTA.termination`: Given `Statewise A.aut` on `Program Bool Bool Q h`, finite generator witness search terminates by depth `2^Fintype.card Q - 1`.
- `UPTA.erasure`: Given `Statewise A.aut` on `Program Bool Bool Q h`, the effective generator construction yields a regular thin witness of rank at most `2^Fintype.card Q - 1`.
- `UPTA.trimmed_erasure`: Given initially unambiguous (`UAut A.aut`) with all states `Retained A.aut`, constructive regular thin erasure witness on `Program Bool Bool Q h`.
- `UPTA.MSO.choice`: No monadic second-order formula `p : Formula 1` selects a unique leaf on every thin ranked binary tree.

### Supporting `Parity.Effective` Word-Automaton Specifications (5)
- `Parity.Effective.scans_iff`: Deterministic scanner acceptance characterization along an explicit run.
- `Parity.Effective.determinize_iff`: Soundness and completeness of finite-tree-factor word determinization (`determinize`).
- `Parity.Effective.pairs_iff`: Rabin-pair to parity-choice translation (`pairChoices`).
- `Parity.Effective.flip`: Priority-shift complementation for bounded infinite parity sequences.
- `Parity.Effective.reject_iff`: Bounded Rabin-pair conjunction complementation used in `UPTA.Reader.both`.

## Alignment & Exclusions

The 17 `comparator.json` targets faithfully cover the paper's main decidability theorem, constructive and nonconstructive erasure theorems, nonseparation theorem, and MSO leaf-choice impossibility theorem while keeping `UPTAChallenge.lean` under 1,000 lines. Specialized structural and separation developments (`UPTA.Budget`, `UPTA.Square`, `UPTA.Decompositions`, `UPTA.Sections`, `UPTA.Partitions`, `UPTA.Substitute`, `UPTA.PeriodicSpine`, `UPTA.PeriodProduct`, `UPTA.Samples`) remain proved inside `Parity/` and `UPTA/` and exported by `UPTASolution.lean`.

## Author Contributions, AI Assistance, and License

Qian Peng and Peiwei Wu explicitly release this Lean 4 formalization repository under the [MIT License](LICENSE). The companion Zenodo manuscript and bundled `main.tex` remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

Qian Peng and Peiwei Wu conceived the research program, shaped the theoretical framework and proof strategy, reviewed and revised the manuscript and Lean 4 formalization scope, and take responsibility for its content. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
