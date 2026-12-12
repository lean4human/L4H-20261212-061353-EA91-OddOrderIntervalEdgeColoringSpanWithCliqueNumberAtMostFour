import Mathlib

structure LinIntervalColoring (n span : ℕ) where
  edges : Finset (Fin n × Fin n)
  color : Fin n × Fin n → ℕ
  ordered : ∀ e ∈ edges, e.1 < e.2
  palette : ∀ e ∈ edges, 1 ≤ color e ∧ color e ≤ span
  proper : ∀ e ∈ edges, ∀ f ∈ edges, ∀ v ∈ ({e.1, e.2} : Finset (Fin n)),
    v ∈ ({f.1, f.2} : Finset (Fin n)) → color e = color f → e = f
  covers : ∀ t : ℕ, 1 ≤ t → t ≤ span → ∃ e ∈ edges, color e = t
  first : Fin n → ℕ
  stop : Fin n → ℕ
  spectrum : ∀ v : Fin n, ∀ t : ℕ,
    (∃ e ∈ edges, color e = t ∧ v ∈ ({e.1, e.2} : Finset (Fin n))) ↔
      first v ≤ t ∧ t < stop v

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    IsGreatest
      {w : ℕ | 0 < w ∧
        ∃ G : LinIntervalColoring n w,
          (SimpleGraph.fromRel (fun u v : Fin n => (u, v) ∈ G.edges)).CliqueFree 5}
      ((3 * n - 5) / 2)
