/-
Written by Claude (falsIF.ai C13 kernel-only certification). Apache-2.0, like the Hall and
Buys-Polak-Zuiddam frameworks it builds on.
-/
import CheckedTable

/-!
# Chaining lemmas for split kernel checks (Claude, falsIF.ai)

The terminal code is checked group by group in separate declarations (so that each kernel
check has a bounded cache).  These lemmas reassemble the group results into Hall's `rowOK`
and `rowWeight` statements.  They are proved once, generically, and contain no data.
-/

namespace C13Chain

open CheckedTable

section
variable {A : Type} [DecidableEq A] (sep : A → A → Bool) {n : ℕ}

/-- The pair condition inside `rowOK` (Hall's `CheckedTable.rowOK`, verbatim). -/
def cond : (A × Row A n) → (A × Row A n) → Bool := fun (a,u) (b,v) => decide (a ≠ b) &&
  (sep a b || crossOK sep u v) && (sep b a || crossOK sep v u)

theorem rowOK_succ_true {s : Row A (n+1)} (h1 : s.all (fun t => rowOK sep t.2) = true)
    (h2 : pairs (cond sep) s = true) : rowOK sep s = true := by
  unfold rowOK
  rw [h1]
  exact h2
end

theorem pairs_cons_true {X : Type} {p : X → X → Bool} {x : X} {xs : List X}
    (h1 : xs.all (p x) = true) (h2 : pairs p xs = true) : pairs p (x :: xs) = true := by
  simp only [pairs, h1, h2, Bool.and_self]

theorem all_cons_true {X : Type} {f : X → Bool} {x : X} {xs : List X}
    (h1 : f x = true) (h2 : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, h1, h2, Bool.and_self]

theorem rowWeight_cons {A : Type} {n : ℕ} (a : A) (u : Row A n) (xs : List (A × Row A n))
    (w : Fin (n+1) → A → ℕ) :
    rowWeight (q := n+1) ((a, u) :: xs) w = w 0 a * rowWeight u (fun i => w i.succ) +
      rowWeight (q := n+1) xs w := by
  simp only [rowWeight, List.map_cons, List.sum_cons]

/-- `rowWeight_cons` at depth three, stated with the literal `3` so that it rewrites the
generated goals syntactically. -/
theorem rowWeight_cons3 {A : Type} (a : A) (u : Row A 2) (xs : List (A × Row A 2))
    (w : Fin 3 → A → ℕ) :
    rowWeight (q := 3) ((a, u) :: xs) w = w 0 a * rowWeight u (fun i => w i.succ) +
      rowWeight (q := 3) xs w := by
  simp only [rowWeight, List.map_cons, List.sum_cons]

theorem rowWeight_nil {A : Type} {n : ℕ} (w : Fin (n+1) → A → ℕ) :
    rowWeight (q := n+1) ([] : List (A × Row A n)) w = 0 := rfl

end C13Chain
