# Decidability of Unambiguous Parity Tree Automaton Recognizability

Qian Peng and Peiwei Wu · v1.0.1 · January 1, 2027

Repository `decidability-of-unambiguous-parity-tree-automaton-recognizability` · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25861097)

## Results

Given a nondeterministic parity automaton on full infinite binary trees,
the manuscript decides whether its language has an unambiguous parity
tree automaton (UPTA) presentation. The algorithm constructs a UPTA on
positive instances without a supplied state or priority bound.

Every finite-state UPTA rejecting the all-zero tree also rejects a regular
tree with at most countably many all-zero branches. For an automaton with
$n$ states, the set of these branches has Cantor–Bendixson rank at most
$2^n-1$, counting the empty set as rank zero. For a trimmed UPTA, the
witness preserves success under erasure from every successful state.

The same argument rules out a monadic second-order formula selecting
exactly one leaf on every ranked binary tree with at most countably many
infinite branches.

## Manuscript

[main.tex](main.tex) contains the definitions, proofs, algorithm and
bibliography. The release PDF was built with Tectonic using the
`xdvipdfmx` backend. For a standard LaTeX build, compile `main.tex`
with pdfLaTeX twice to resolve cross-references. The two build routes
can produce different pagination and PDF bytes.

The source uses the article class, Latin Modern, AMS packages, geometry,
microtype, booktabs and hyperref. It needs no external figures,
bibliography database or generated data files.

## Reproduce the finite checks

Run the following command from the repository root with Python 3.9 or
later and assertions enabled. Only the standard library is needed.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

A successful run exits with status 0 and ends with
`PASS. All finite checks completed.` The checks include

- regular erasure witnesses with exact discovery rounds and ranks
  $(1,1)$, $(2,2)$, $(3,3)$ and $(4,4)$ for right-step budgets 0 through 3
- a round-zero witness for a 1,100-state cyclic table and rank zero for
  a chain with its first mark at depth 349
- 75 randomized priority checks sampled from `0..4` comparing periodic spine profiles with full parity games (so individual trials may use a single parity), plus a fixed example with competing even and odd loops
- all 449 transformation monoids on three labelled points in which every
  element has a fixed point, covering 2,679 choices of a nonsingleton
  idempotent image and a base point within it
- the minimal closed algebras of sizes 4, 9, 16 and 25
- exhaustive binary tables through size four, including 46,340 four-point
  orbits after the fixed-point and surjectivity checks, with no orbit
  satisfying the reversible-pair coverage condition

The Python program implements the erasure construction and finite checks.
The general recognizability algorithm, including MSO decision and
infinite-word determinization, is presented in the manuscript.

## Construct a witness in Python

```python
from verify import bounded_rights, branch_rank, erasure_witness, profile_on_graph

table, priority = bounded_rights(2)
graph, root, profile, round_number = erasure_witness(table, priority)
blank = profile_on_graph([(0, 0, 0)], 0, table, priority)
assert profile == profile_on_graph(graph, root, table, priority)
assert profile <= blank
assert branch_rank(graph, root) == 3
```

States are numbered from zero. Each `table[q, a]` lists the allowed
pairs of child states on bit `a`, with a missing key denoting no rows.
The largest priority seen infinitely often on each branch must be even.
The existence guarantee requires unambiguity from every state. The
function does not test this hypothesis. It returns `None` if saturation
finds no included profile.

Each generator entry is a triple `(bit, left_vertex, right_vertex)`.
Unfold from `root` to obtain the witness. The returned `profile` is the
set of successful states at that root. The discovery round bounds the
rank of the set of all-zero branches.

## Resource limits

The membership game uses an explicit work stack. The rank calculation
visits zero vertices reachable from the root through zeros, then evaluates
their strongly connected components in reverse topological order. Neither
routine needs a larger Python recursion limit.

Time and memory can still limit the witness search. With $n$ states and
$d$ distinct priorities, there are at most $2^n$ profiles and up to
$2^{n^2 d}$ distinct period relations per round. The search retains a
word for each relation and a generator for each discovered profile.
Setting `audit=True` also solves a membership game for each period
product. The 1,100-state test stops before the first expansion. The
exhaustive binary-table checks cover sizes one through four.

## Lean 4 formalization

The separate archive `UPTA-Recognizability-lean4.tar.gz` formalizes all 18 numbered theorems, propositions, lemmas, and corollaries in the manuscript (`UPTA.decision`, `UPTA.erasure`, `UPTA.MSO.choice`, and all supporting results). The executable routines `UPTA.erase` / `UPTA.eraseTrimmed` target statewise unambiguous or trimmed inputs, while general UPTA erasure existence is proved nonconstructively by `UPTA.separate` in accordance with Theorem 1.2. Inside the archive, `SCOPE.md` maps each result to its Lean file and declarations (including `UPTA/Sections.lean` for Lemma 9.1 and `UPTA/Partitions.lean` for Lemma 9.2) and documents the adapted `Parity/` library layout.

## Citation and license

Use [CITATION.cff](CITATION.cff) for software citation details. The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and the verification software (`verify.py`) and Lean 4 code under the [MIT License](LICENSE).

[SHA256SUMS.txt](SHA256SUMS.txt) covers the six release files
`CITATION.cff`, `LICENSE`, `README.md`, `main.pdf`, `main.tex` and
`verify.py`. The manifest excludes itself and all dotfiles.
