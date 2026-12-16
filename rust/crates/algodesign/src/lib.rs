// SPDX-License-Identifier: Apache-2.0
//! Implementations for the textbook *Modern Algorithm Design*, one module per book topic.
//!
//! - [`searching`]: the Search chapter -- sequential and binary search, the
//!   binary search tree, the left-leaning and the standard red-black tree, the treap, the B-tree
//!   and the LSM-tree.
//! - [`strings`]: the Strings chapter -- Rabin-Karp, the trie and Patricia
//!   tree, the suffix array and LCP array, the Burrows-Wheeler transform, rank/select directories
//!   and the FM-index.
//! - [`geometry`]: the geometry chapter -- the scan, the k-d tree and the range tree, the
//!   orientation test, random projection, LSH, HNSW and RaBitQ.
//! - [`graphs`]: the Graphs chapter -- directed and undirected graphs as sorted rows, the
//!   topological order, strong components, 2-SAT, bridges and blocks, and union-find, with and
//!   without undo.
//! - [`paths`]: the Paths chapter -- networks of arrows with integer costs, breadth-first search
//!   and Dijkstra's walk.
//! - [`flows`]: the Flow chapter -- max flow as one loop around a path rule (Dinic's, the default;
//!   Edmonds–Karp's; capacity scaling), answering with a flow and a cut of the same amount; and
//!   the cheapest flow of a given amount.
//! - [`lp`]: the Linear programming chapter -- exact fractions and the duality certificate check,
//!   which passes exactly when dual prices prove a solution optimal; the simplex method; and the
//!   min-cost flow lower bound from node potentials, on the Flow chapter's network.
//! - [`approx`]: the Approximation chapter -- greedy set cover with dual fitting, within `H(d)`
//!   of an optimal cover; set cover from the covering LP, by threshold rounding (within `f` times
//!   the optimum) and by randomized rounding (expected cost within `2⌈ln 2n⌉` times the LP value);
//!   multiplicative weights, within `ln n / η + η T` of the best option; primal-dual vertex cover,
//!   within twice the optimum, and primal-dual set cover, within `f` times the optimum; tours of a
//!   metric (the double tree, Christofides, 2-opt); the knapsack FPTAS, within `(1 − ε)` of the
//!   optimum.
//!
//! Each topic module re-exports its main types, so `algodesign::searching::Bst` names the same
//! type as `algodesign::searching::bst::Bst`. Most modules mirror a Lean file under
//! `lean/AlgoDesign/`, where the structure's properties are proved; each topic module says which.
//!
//! Unit tests that need private internals are in `src/<topic>/unit_tests/`; tests of the public
//! API are in `tests/`.

pub mod approx;
pub mod flows;
pub mod geometry;
pub mod graphs;
pub mod lp;
pub mod paths;
pub(crate) mod rng;
pub mod searching;
pub mod strings;
