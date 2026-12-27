import Std

/-! Local-to-global refinement for encodings, loops and typed buffers. -/

namespace CryptoAutomation.Sequence
variable {α β γ σ τ : Type}

/-- A membership-dependent inverse is enough to cancel two passes. -/
theorem map_inverse {xs : List α} {f : α → β} {g : β → α}
    (step : ∀ x ∈ xs, g (f x) = x) : (xs.map f).map g = xs := by
  rw [List.map_map]
  apply List.map_congr_left (g := id) (l := xs) _ |>.trans (List.map_id _)
  exact step

/-- Lift a relational invariant through a left fold over encoded inputs. -/
theorem fold_rel {encode : α → β} {impl : σ → β → σ} {spec : τ → α → τ}
    {R : σ → τ → Prop}
    (step : ∀ u v x, R u v → R (impl u (encode x)) (spec v x))
    (xs : List α) {s : σ} {t : τ} (initial : R s t) :
    R ((xs.map encode).foldl impl s) (xs.foldl spec t) := by
  induction xs generalizing s t with
  | nil => exact initial
  | cons x xs ih => exact ih (step s t x initial)

/-- Two implementations agree when their steps agree on encoded inputs.
Separating the generic induction avoids unfolding expensive step definitions. -/
theorem fold_map_eq {encode : α → β} {f g : σ → β → σ}
    (step : ∀ v p, f v (encode p) = g v (encode p)) (xs : List α) (s : σ) :
    (xs.map encode).foldl f s = (xs.map encode).foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, step, ih]

/-- Equalities through a map can be checked only on reachable inputs. -/
theorem map_eq {xs : List α} {f : α → β} {g : β → γ} {h : α → γ}
    (step : ∀ x ∈ xs, g (f x) = h x) : (xs.map f).map g = xs.map h := by
  rw [List.map_map]
  exact List.map_congr_left step

end CryptoAutomation.Sequence

/-- Focus on one reachable element of a mapped list. -/
macro "map_step" x:ident h:ident : tactic =>
  `(tactic|
    (first | apply CryptoAutomation.Sequence.map_eq | apply CryptoAutomation.Sequence.map_inverse) <;>
    intro $x $h)
