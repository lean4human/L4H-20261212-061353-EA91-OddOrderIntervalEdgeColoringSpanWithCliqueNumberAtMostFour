import Target
import IntervalColoring.CliqueFreeFourOdd

/-
Lean proof of the odd-order clique-number-at-most-four case of Yu-Chia Lin's interval
edge-coloring span question (arXiv:2612.05310v1). The helper modules are adapted from
TrureTuring D5/S3/Combinatorics/Graph/EdgeColouring at commit
4c0789770a8da1961b162267b01997b7b64a9581 (Apache-2.0).
-/

/-- The target's interval coloring as a TrureTuring coloring (identical fields). -/
def LinBridge.toColoring {n w : ℕ} (G : LinIntervalColoring n w) : IntervalColoring.Coloring n w :=
  ⟨G.edges, G.color, G.ordered, G.palette, G.proper, G.covers, G.first, G.stop, G.spectrum⟩

/-- A TrureTuring coloring as the target's interval coloring (identical fields). -/
def LinBridge.ofColoring {n w : ℕ} (G : IntervalColoring.Coloring n w) : LinIntervalColoring n w :=
  ⟨G.edges, G.color, G.ordered, G.palette, G.proper, G.covers, G.first, G.stop, G.spectrum⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn hodd
  have h := IntervalColoring.isGreatest_cliqueFree_of_odd hn hodd
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := h.1
    refine ⟨?_, LinBridge.ofColoring G, hG⟩
    omega
  · rintro w ⟨_, G, hG⟩
    exact h.2 ⟨LinBridge.toColoring G, hG⟩
