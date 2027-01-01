# Decidability of Unambiguous Parity Tree Automaton Recognizability

Qian Peng and Peiwei Wu · January 1, 2027

Repository `decidability-of-unambiguous-parity-tree-automaton-recognizability`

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
bibliography. It uses the standard LaTeX article class, Latin Modern,
AMS packages, geometry, microtype, booktabs and hyperref. Two pdfLaTeX
passes resolve the cross-references. No external figures, bibliography
database or generated data files are needed.

## Reproduce the finite checks

Run the following command from the repository root with Python 3.9 or
later and assertions enabled. Only the standard library is needed.

```sh
python3 verify.py
```

A successful run exits with status 0 and ends with
`PASS. All finite checks completed.` The checks include

- regular erasure witnesses of ranks 1, 2, 3 and 4 for the four examples
  with bounded numbers of right steps
- 75 comparisons of periodic spine values with full parity games
- all 449 transformation monoids on three labelled points in which every
  element has a fixed point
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

## Citation and license

Use [CITATION.cff](CITATION.cff) for software citation details. The
release is distributed under the [MIT License](LICENSE).
