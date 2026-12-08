import ShannonBounds.Layered

/-!
# Reflection for finite BPZ substitution tables

`Row A q` groups the listed words by successive letters. An occupied leaf is
`true`. Each non-leaf is a list of letter/child pairs with distinct labels.
`crossOK` stops descending as soon as the two prefix letters separate.
`rowOK` checks both directions, so the API needs no symmetry hypothesis.

## Generator interface

* Emit explicit types on trie definitions, e.g. `def t : Row (Fin 58) 2 := [(1, [(9, true)])]`.
  Use one branch per distinct first letter and recurse on the suffixes. Reuse named
  definitions for identical suffix tries. Reject duplicate source words during encoding.
* For a sparse substitution emit `es : List (A × Row A q)` containing the nonempty
  rows. Prove `h : sparseOK sep es = true` by `rfl`, then use `mkSparseSubst sep es h`.
  After the BPZ weight recurrence, rewrite with `sum_mkSparseSubst`. This leaves
  `rowWeight (lookupRow es a) w` for the child weights `w : Fin q → A → ℕ`.
* For a terminal row prove `h : rowOK sep t = true` by `rfl` and use `mkCode sep t h`.
  The theorem `sum_mkCode sep t h w` rewrites the BPZ terminal polynomial to
  `rowWeight t w`. Apply independently proved child weights before reducing arithmetic.
* For literal flat word lists use `mkCodeList` or `mkSubstLists` with `listOK` and
  `listCrossOK`. Their sum lemmas rewrite to `listWeight`, the sum over the input list
  of a short recursive coordinate product. `rowWeight_eq_listWeight` relates both forms.

-/

namespace CheckedTable

variable {A : Type} {q : ℕ}

abbrev Word (A : Type*) (q : ℕ) := Fin q → A

/-- A prefix partition of a list of words. -/
def Row (A : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => List (A × Row A n)

def words : {q : ℕ} → Row A q → List (Word A q)
  | 0, r => Bool.rec [] [Fin.elim0] r
  | n+1, r => r.flatMap fun (a,t) => (words (q := n) t).map (Fin.cons a)

def crossOK (sep : A → A → Bool) : {q : ℕ} → Row A q → Row A q → Bool
  | 0, s, t => !(s && t)
  | n+1, s, t => s.all fun (a,u) => t.all fun (b,v) =>
      sep a b || crossOK sep (q := n) u v

/-- Test the strictly upper triangle of the given list. -/
def pairs {X : Type*} (p : X → X → Bool) : List X → Bool
  | [] => true
  | x :: xs => xs.all (p x) && pairs p xs

private theorem pairs_spec {X : Type*} (p : X → X → Bool) (xs : List X) :
    pairs p xs = true ↔ xs.Pairwise (fun x y => p x y = true) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simp [pairs, ih, List.all_eq_true]

def rowOK [DecidableEq A] (sep : A → A → Bool) : {q : ℕ} → Row A q → Bool
  | 0, _ => true
  | n+1, s => s.all (fun t => rowOK sep (q := n) t.2) &&
      pairs (fun (a,u) (b,v) => decide (a ≠ b) &&
        (sep a b || crossOK sep u v) && (sep b a || crossOK sep v u)) s

def Apart (sep : A → A → Bool) (x y : Word A q) : Prop :=
  ∃ i, sep (x i) (y i) = true

private theorem apart_cons {sep : A → A → Bool} {a b : A} {x y : Word A q}
    (h : sep a b = true ∨ Apart sep x y) : Apart sep (Fin.cons a x) (Fin.cons b y) := by
  rcases h with h | ⟨i,h⟩
  · exact ⟨0, by simpa using h⟩
  · exact ⟨i.succ, by simpa using h⟩

theorem crossOK_sound {sep : A → A → Bool} : ∀ {q} {s t : Row A q},
    crossOK sep s t = true → ∀ x ∈ words s, ∀ y ∈ words t, Apart sep x y := by
  intro q
  induction q with
  | zero =>
    intro s t h x hx y hy
    cases s <;> cases t <;> simp_all [words, crossOK]
  | succ n ih =>
    intro s t h x hx y hy
    obtain ⟨⟨a,u⟩, hu, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨b,v⟩, hv, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    have hs := List.all_eq_true.mp (List.all_eq_true.mp h (a,u) hu) (b,v) hv
    exact apart_cons ((Bool.or_eq_true_iff.mp hs).imp_right fun h => ih h _ hx' _ hy')

private def Good (sep : A → A → Bool) (x y : Word A q) :=
  x ≠ y ∧ Apart sep x y ∧ Apart sep y x

private theorem rowOK_sound [DecidableEq A] {sep : A → A → Bool} :
    ∀ {q} {r : Row A q}, rowOK sep r = true → (words r).Pairwise (Good sep) := by
  intro q
  induction q with
  | zero =>
    intro r _
    cases r <;> simp [words]
  | succ n ih =>
    intro r h
    obtain ⟨sub,cs⟩ := Bool.and_eq_true_iff.mp h
    apply List.pairwise_flatMap.mpr
    constructor
    · intro ⟨a,u⟩ hu
      apply List.pairwise_map.mpr
      refine (ih (List.all_eq_true.mp sub (a,u) hu)).imp ?_
      intro x y ⟨hne,hxy,hyx⟩
      exact ⟨fun he => hne (funext fun i => by simpa using congrFun he i.succ),
        apart_cons (.inr hxy), apart_cons (.inr hyx)⟩
    · apply ((pairs_spec _ _).mp cs).imp
      intro ⟨a,u⟩ ⟨b,v⟩ h x hx y hy
      obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hy
      change ((decide (a ≠ b) && (sep a b || crossOK sep u v)) &&
        (sep b a || crossOK sep v u)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      exact ⟨fun he => h.1.1 (by simpa using congrFun he 0),
        apart_cons (h.1.2.imp_right fun hc => crossOK_sound hc _ hx' _ hy'),
        apart_cons (h.2.imp_right fun hc => crossOK_sound hc _ hy' _ hx')⟩

private theorem within {sep : A → A → Bool} {xs : List (Word A q)}
    (h : xs.Pairwise (Good sep)) {x y} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    Apart sep x y := by
  let P := fun x y : Word A q => x ≠ y → Apart sep x y
  have forward : xs.Pairwise P := h.imp fun h _ => h.2.1
  have backward : xs.Pairwise (flip P) := h.imp fun h _ => h.2.2
  exact List.Pairwise.forall_of_forall_of_flip (fun a _ h => (h rfl).elim)
    forward backward hx hy hne

private def asFinset {X : Type*} (xs : List X) (h : xs.Nodup) : Finset X :=
  ⟨(xs : Multiset X), h⟩

private theorem sum_asFinset {X : Type*} (xs : List X) (h : xs.Nodup) (f : X → ℕ) :
    (asFinset xs h).sum f = (xs.map f).sum := by
  classical
  have he : asFinset xs h = xs.toFinset := by
    ext x
    exact List.mem_toFinset.symm
  exact he ▸ List.sum_toFinset f h

def mkCode [Fintype A] [DecidableEq A] (sep : A → A → Bool) (row : Row A q)
    (hrow : rowOK sep row = true) : ShannonBounds.Code A sep q where
  C := asFinset (words row) ((rowOK_sound hrow).imp fun h => h.1)
  hsep := fun _ hx _ hy hne => within (rowOK_sound hrow) hx hy hne

def mkSubst [Fintype A] [DecidableEq A] (sep : A → A → Bool) (rows : A → Row A q)
    (hrows : ∀ a, rowOK sep (rows a) = true)
    (hcross : ∀ a b, sep a b = true → crossOK sep (rows a) (rows b) = true) :
    ShannonBounds.Subst A sep q where
  T a := asFinset (words (rows a)) ((rowOK_sound (hrows a)).imp fun h => h.1)
  hin := fun a _ hx _ hy hne => within (rowOK_sound (hrows a)) hx hy hne
  hcross := fun a b hab _ hx _ hy => crossOK_sound (hcross a b hab) _ hx _ hy

/-- Fold a product over the short coordinate list. -/
def wordWeight : {q : ℕ} → Word A q → (Fin q → A → ℕ) → ℕ
  | 0, _, _ => 1
  | n+1, x, w => w 0 (x 0) * wordWeight (q := n) (fun i => x i.succ) (fun i => w i.succ)

theorem wordWeight_eq (x : Word A q) (w : Fin q → A → ℕ) :
    wordWeight x w = ∏ i, w i (x i) := by
  induction q with
  | zero => simp [wordWeight]
  | succ n ih => rw [Fin.prod_univ_succ, wordWeight, ih]

def listWeight (xs : List (Word A q)) (w : Fin q → A → ℕ) : ℕ :=
  (xs.map fun x => wordWeight x w).sum

/-- Evaluate the weighted sum directly over the prefix lists. -/
def rowWeight : {q : ℕ} → Row A q → (Fin q → A → ℕ) → ℕ
  | 0, r, _ => Bool.rec 0 1 r
  | n+1, r, w => (r.map fun (a,u) =>
      w 0 a * rowWeight (q := n) u (fun i => w i.succ)).sum

theorem rowWeight_eq_listWeight (row : Row A q) (w : Fin q → A → ℕ) :
    rowWeight row w = listWeight (words row) w := by
  induction q with
  | zero => cases row <;> simp [rowWeight, words, listWeight, wordWeight]
  | succ n ih =>
    change _ = ((row.flatMap _).map _).sum
    induction row with
    | nil => rfl
    | cons p ps tail =>
      rcases p with ⟨a,u⟩
      change w 0 a * rowWeight u _ + rowWeight (q := n+1) ps w = _
      rw [tail, ih]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      congr 1
      symm
      simpa [Function.comp_def, wordWeight, listWeight] using
        List.sum_map_mul_left (words u) (fun x => wordWeight x (fun i => w i.succ)) (w 0 a)

theorem sum_mkCode [Fintype A] [DecidableEq A] (sep : A → A → Bool) (row : Row A q)
    (hrow : rowOK sep row = true) (w : Fin q → A → ℕ) :
    (∑ x ∈ (mkCode sep row hrow).C, ∏ i, w i (x i)) = rowWeight row w := by
  rw [rowWeight_eq_listWeight]
  simpa only [mkCode, mkSubst, listWeight, wordWeight_eq] using sum_asFinset (words row) _ (fun x => ∏ i, w i (x i))

theorem sum_mkSubst [Fintype A] [DecidableEq A] (sep : A → A → Bool) (rows : A → Row A q)
    (hrows : ∀ a, rowOK sep (rows a) = true)
    (hcross : ∀ a b, sep a b = true → crossOK sep (rows a) (rows b) = true)
    (a : A) (w : Fin q → A → ℕ) :
    (∑ x ∈ (mkSubst sep rows hrows hcross).T a, ∏ i, w i (x i)) = rowWeight (rows a) w := by
  rw [rowWeight_eq_listWeight]
  simpa only [mkCode, mkSubst, listWeight, wordWeight_eq] using
    sum_asFinset (words (rows a)) _ (fun x => ∏ i, w i (x i))


/-! ## Flat lists for small tables -/

def wordApart (sep : A → A → Bool) (x y : Word A q) : Bool :=
  (List.finRange q).any fun i => sep (x i) (y i)

private theorem wordApart_spec (sep : A → A → Bool) (x y : Word A q) :
    wordApart sep x y = true ↔ Apart sep x y := by
  simp [wordApart, Apart, List.any_eq_true]

def listOK [DecidableEq A] (sep : A → A → Bool) (xs : List (Word A q)) : Bool :=
  pairs (fun x y => decide (x ≠ y) && wordApart sep x y && wordApart sep y x) xs

def listCrossOK (sep : A → A → Bool) (xs ys : List (Word A q)) : Bool :=
  xs.all fun x => ys.all fun y => wordApart sep x y

private theorem listOK_sound [DecidableEq A] {sep : A → A → Bool} {xs : List (Word A q)}
    (h : listOK sep xs = true) : xs.Pairwise (Good sep) := by
  apply ((pairs_spec _ _).mp h).imp
  intro x y h
  simp only [Bool.and_eq_true, decide_eq_true_eq, wordApart_spec] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def mkCodeList [Fintype A] [DecidableEq A] (sep : A → A → Bool) (xs : List (Word A q))
    (h : listOK sep xs = true) : ShannonBounds.Code A sep q where
  C := asFinset xs ((listOK_sound h).imp fun h => h.1)
  hsep := fun _ hx _ hy hne => within (listOK_sound h) hx hy hne

def mkSubstLists [Fintype A] [DecidableEq A] (sep : A → A → Bool)
    (xs : A → List (Word A q)) (hin : ∀ a, listOK sep (xs a) = true)
    (hc : ∀ a b, sep a b = true → listCrossOK sep (xs a) (xs b) = true) :
    ShannonBounds.Subst A sep q where
  T a := asFinset (xs a) ((listOK_sound (hin a)).imp fun h => h.1)
  hin := fun a _ hx _ hy hne => within (listOK_sound (hin a)) hx hy hne
  hcross := fun a b hab x hx y hy => (wordApart_spec _ x y).mp
    (List.all_eq_true.mp (List.all_eq_true.mp (hc a b hab) x hx) y hy)

theorem sum_mkCodeList [Fintype A] [DecidableEq A] (sep : A → A → Bool)
    (xs : List (Word A q)) (h : listOK sep xs = true) (w : Fin q → A → ℕ) :
    (∑ x ∈ (mkCodeList sep xs h).C, ∏ i, w i (x i)) = listWeight xs w := by
  simpa only [mkCodeList, listWeight, wordWeight_eq] using sum_asFinset xs _ (fun x => ∏ i, w i (x i))

theorem sum_mkSubstLists [Fintype A] [DecidableEq A] (sep : A → A → Bool)
    (xs : A → List (Word A q)) (hin : ∀ a, listOK sep (xs a) = true)
    (hc : ∀ a b, sep a b = true → listCrossOK sep (xs a) (xs b) = true)
    (a : A) (w : Fin q → A → ℕ) :
    (∑ x ∈ (mkSubstLists sep xs hin hc).T a, ∏ i, w i (x i)) = listWeight (xs a) w := by
  simpa only [mkSubstLists, listWeight, wordWeight_eq] using
    sum_asFinset (xs a) _ (fun x => ∏ i, w i (x i))

/-! ## Sparse substitution tables

Only the listed parent labels and pairs of their rows are traversed. Omitted
labels have empty rows. Duplicate parent labels fail the check.
-/

def emptyRow (A : Type) : (q : ℕ) → Row A q
  | 0 => false
  | _+1 => []

def lookupRow [DecidableEq A] (entries : List (A × Row A q)) (a : A) : Row A q :=
  (entries.lookup a).getD (emptyRow A q)

def sparseOK [DecidableEq A] (sep : A → A → Bool) (entries : List (A × Row A q)) : Bool :=
  pairs (fun p t => decide (p.1 ≠ t.1)) entries &&
  entries.all (fun p => rowOK sep p.2) &&
  entries.all (fun p => entries.all (fun t => !sep p.1 t.1 || crossOK sep p.2 t.2))

private theorem lookupRow_cases [DecidableEq A] (entries : List (A × Row A q)) (a : A) :
    (a, lookupRow entries a) ∈ entries ∨ lookupRow entries a = emptyRow A q := by
  cases h : entries.lookup a with
  | none => exact .inr (by simp [lookupRow, h])
  | some r =>
    left
    obtain ⟨xs, ys, he, _⟩ := List.lookup_eq_some_iff.mp h
    simp only [lookupRow, h, Option.getD_some]
    rw [he]
    simp

private theorem rowOK_empty [DecidableEq A] (sep : A → A → Bool) :
    rowOK sep (emptyRow A q) = true := by cases q <;> rfl

private theorem crossOK_empty_left (sep : A → A → Bool) (r : Row A q) :
    crossOK sep (emptyRow A q) r = true := by cases q <;> rfl

private theorem crossOK_empty_right (sep : A → A → Bool) (r : Row A q) :
    crossOK sep r (emptyRow A q) = true := by
  cases q with
  | zero => cases r <;> rfl
  | succ n =>
    apply List.all_eq_true.mpr
    intro ⟨a,u⟩ _
    simp [emptyRow]

def mkSparseSubst [Fintype A] [DecidableEq A] (sep : A → A → Bool)
    (entries : List (A × Row A q)) (h : sparseOK sep entries = true) :
    ShannonBounds.Subst A sep q := by
  obtain ⟨⟨_,hr⟩, hc⟩ := (show (_ ∧ _) ∧ _ by simpa only [sparseOK, Bool.and_eq_true] using h)
  apply mkSubst sep (lookupRow entries)
  · intro a
    rcases lookupRow_cases entries a with ha | he
    · exact List.all_eq_true.mp hr _ ha
    · rw [he, rowOK_empty]
  · intro a b hab
    rcases lookupRow_cases entries a with ha | he
    · rcases lookupRow_cases entries b with hb | he
      · have hpair := List.all_eq_true.mp (List.all_eq_true.mp hc _ ha) _ hb
        simpa [hab] using hpair
      · rw [he, crossOK_empty_right]
    · rw [he, crossOK_empty_left]

theorem sum_mkSparseSubst [Fintype A] [DecidableEq A] (sep : A → A → Bool)
    (entries : List (A × Row A q)) (h : sparseOK sep entries = true) (a : A) (w : Fin q → A → ℕ) :
    (∑ x ∈ (mkSparseSubst sep entries h).T a, ∏ i, w i (x i)) =
      rowWeight (lookupRow entries a) w := by
  unfold mkSparseSubst
  apply sum_mkSubst

end CheckedTable
