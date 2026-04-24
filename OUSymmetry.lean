/-
  OUSymmetry.lean — Without Transit: The Binary Limitation

  The left arm of the dependency diamond.

  This file proves: WITHOUT Transit, no element of the observer's
  binary tree squares to negation. The boundary flip (sigmaAt) is
  a half-turn, an involution; no quarter-turn exists. The observer
  is confined to a single Cayley-Dickson level.

  OUTransformation (right arm) proves the complement: WITH Transit,
  such an element necessarily exists. The mark moves through the
  locus, opening a new direction. Together, the two arms state that
  Transit is necessary and sufficient for doubling.

  Part 1: The Bit Flip — flipFirst on List Bool
  Part 2: The Boundary Flip on InfObj — sigmaAt
  Part 3: Properties of the Flip — involution, kind preservation
  Part 4: Self-Reference — commutation with subtree embedding
  Part 5: The ℤ₂ Limitation — discrete_wall, no_quarter_turn
  Part 6: Ground Reversal — sign flipping at every depth
-/
import OUDiscrete

namespace OUSymmetry

open OU OUDiscrete

/-! ## Axiom-free list helpers -/

private theorem list_length_append : ∀ (l₁ : List α) (l₂ : List α),
    (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], l₂ => (Nat.zero_add l₂.length).symm
  | _ :: l₁, l₂ => by
    show (l₁ ++ l₂).length + 1 = (l₁.length + 1) + l₂.length
    rw [list_length_append l₁ l₂, Nat.succ_add]

private theorem mem_append_ax {a : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) :
    a ∈ l₁ ∨ a ∈ l₂ := by
  induction l₁ with
  | nil => exact Or.inr h
  | cons x xs ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h => cases ih h with
      | inl h => exact Or.inl (List.Mem.tail _ h)
      | inr h => exact Or.inr h

private theorem mem_of_mem_left_ax {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) : a ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (ih h)

private theorem mem_of_mem_right_ax {a : α} {l₁ l₂ : List α} (h : a ∈ l₂) : a ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

private theorem mem_singleton_ax {a b : α} (h : a ∈ [b]) : a = b := by
  cases h with
  | head => rfl
  | tail _ h => nomatch h

private theorem list_drop_length_pos {l : List α} (h : l.drop n = []) (hlt : l.length > n) : False := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.lt_irrefl _ hlt
    | cons _ _ => nomatch h
  | succ n ih =>
    cases l with
    | nil => exact Nat.not_lt_zero _ hlt
    | cons _ rest => exact ih h (Nat.lt_of_succ_lt_succ hlt)

/-! ## Part 1: The Bit Flip -/

/-- Flip the first element of a list. -/
def flipFirst : List Bool → List Bool
  | [] => []
  | (b :: rest) => (!b) :: rest

theorem flipFirst_involutive : ∀ s, flipFirst (flipFirst s) = s
  | [] => rfl
  | b :: rest => by cases b <;> rfl

/-! ## Part 2: The Boundary Flip on InfObj -/

/-- The flip at boundary p. For objects whose path strictly extends p,
    flip the first bit of the suffix. Everything else is fixed. -/
def sigmaAt (p : List Bool) : InfObj → InfObj
  | .ground => .ground
  | .locus q =>
      if q.length > p.length ∧ q.take p.length = p
      then .locus (p ++ flipFirst (q.drop p.length))
      else .locus q
  | .mark q =>
      if q.length > p.length ∧ q.take p.length = p
      then .mark (p ++ flipFirst (q.drop p.length))
      else .mark q
  | .boundary q =>
      if q.length > p.length ∧ q.take p.length = p
      then .boundary (p ++ flipFirst (q.drop p.length))
      else .boundary q

/-! ## Part 3: Properties of the Flip -/

private theorem flipFirst_length : ∀ (l : List Bool), (flipFirst l).length = l.length
  | [] => rfl
  | _ :: _ => rfl

private theorem sigmaAt_invol_helper (p q : List Bool)
    (h : q.length > p.length ∧ q.take p.length = p) :
    let q' := p ++ flipFirst (q.drop p.length)
    q'.length > p.length ∧ q'.take p.length = p ∧
    p ++ flipFirst (q'.drop p.length) = q := by
  obtain ⟨hlen, htake⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [list_length_append, flipFirst_length]
    cases hd : q.drop p.length with
    | nil => exact absurd (list_drop_length_pos hd hlen) False.elim
    | cons b rest =>
      show p.length + (rest.length + 1) > p.length
      exact Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)
  · exact List.take_left
  · rw [List.drop_left, flipFirst_involutive, ← List.take_append_drop p.length q, htake]
    rw [List.drop_left]

private theorem sigmaAt_locus_invol (p q : List Bool) :
    sigmaAt p (sigmaAt p (InfObj.locus q)) = InfObj.locus q := by
  by_cases h : q.length > p.length ∧ q.take p.length = p
  · have hstep1 : sigmaAt p (InfObj.locus q) = InfObj.locus (p ++ flipFirst (q.drop p.length)) := if_pos h
    rw [hstep1]
    have ⟨h1, h2, h3⟩ := sigmaAt_invol_helper p q h
    have hstep2 : sigmaAt p (InfObj.locus (p ++ flipFirst (q.drop p.length))) =
        InfObj.locus (p ++ flipFirst ((p ++ flipFirst (q.drop p.length)).drop p.length)) := if_pos ⟨h1, h2⟩
    rw [hstep2, h3]
  · have hstep : sigmaAt p (InfObj.locus q) = InfObj.locus q := if_neg h
    rw [hstep, hstep]

private theorem sigmaAt_mark_invol (p q : List Bool) :
    sigmaAt p (sigmaAt p (InfObj.mark q)) = InfObj.mark q := by
  by_cases h : q.length > p.length ∧ q.take p.length = p
  · have hstep1 : sigmaAt p (InfObj.mark q) = InfObj.mark (p ++ flipFirst (q.drop p.length)) := if_pos h
    rw [hstep1]
    have ⟨h1, h2, _⟩ := sigmaAt_invol_helper p q h
    have hstep2 : sigmaAt p (InfObj.mark (p ++ flipFirst (q.drop p.length))) =
        InfObj.mark (p ++ flipFirst ((p ++ flipFirst (q.drop p.length)).drop p.length)) := if_pos ⟨h1, h2⟩
    rw [hstep2]; exact congrArg InfObj.mark (sigmaAt_invol_helper p q h).2.2
  · have hstep : sigmaAt p (InfObj.mark q) = InfObj.mark q := if_neg h
    rw [hstep, hstep]

private theorem sigmaAt_boundary_invol (p q : List Bool) :
    sigmaAt p (sigmaAt p (InfObj.boundary q)) = InfObj.boundary q := by
  by_cases h : q.length > p.length ∧ q.take p.length = p
  · have hstep1 : sigmaAt p (InfObj.boundary q) = InfObj.boundary (p ++ flipFirst (q.drop p.length)) := if_pos h
    rw [hstep1]
    have ⟨h1, h2, _⟩ := sigmaAt_invol_helper p q h
    have hstep2 : sigmaAt p (InfObj.boundary (p ++ flipFirst (q.drop p.length))) =
        InfObj.boundary (p ++ flipFirst ((p ++ flipFirst (q.drop p.length)).drop p.length)) := if_pos ⟨h1, h2⟩
    rw [hstep2]; exact congrArg InfObj.boundary (sigmaAt_invol_helper p q h).2.2
  · have hstep : sigmaAt p (InfObj.boundary q) = InfObj.boundary q := if_neg h
    rw [hstep, hstep]

/-- The boundary flip is an involution: applying it twice returns
    every object to its original position. -/
theorem sigmaAt_involutive (p : List Bool) :
    ∀ x, sigmaAt p (sigmaAt p x) = x := by
  intro x; cases x with
  | ground => rfl
  | locus q => exact sigmaAt_locus_invol p q
  | mark q => exact sigmaAt_mark_invol p q
  | boundary q => exact sigmaAt_boundary_invol p q

theorem sigmaAt_preserves_kind (p : List Bool) :
    ∀ x, infKind (sigmaAt p x) = infKind x := by
      intro x
      cases x with
      | ground => rfl
      | locus q => dsimp only [sigmaAt]; split_ifs <;> rfl
      | mark q => dsimp only [sigmaAt]; split_ifs <;> rfl
      | boundary q => dsimp only [sigmaAt]; split_ifs <;> rfl

private theorem append_cons_length_gt (p : List Bool) (b : Bool) (s : List Bool) :
    (p ++ (b :: s)).length > p.length := by
  rw [list_length_append]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos s.length)

theorem sigmaAt_swaps_forward (p s : List Bool) :
    sigmaAt p (.locus (p ++ (true :: s))) =
      .locus (p ++ (false :: s)) := by
  show (if (p ++ (true :: s)).length > p.length ∧ (p ++ (true :: s)).take p.length = p
    then InfObj.locus (p ++ flipFirst ((p ++ (true :: s)).drop p.length))
    else InfObj.locus (p ++ (true :: s))) = _
  rw [if_pos ⟨append_cons_length_gt p true s, List.take_left⟩, List.drop_left]; rfl

theorem sigmaAt_swaps_back (p s : List Bool) :
    sigmaAt p (.locus (p ++ (false :: s))) =
      .locus (p ++ (true :: s)) := by
  show (if (p ++ (false :: s)).length > p.length ∧ (p ++ (false :: s)).take p.length = p
    then InfObj.locus (p ++ flipFirst ((p ++ (false :: s)).drop p.length))
    else InfObj.locus (p ++ (false :: s))) = _
  rw [if_pos ⟨append_cons_length_gt p false s, List.take_left⟩, List.drop_left]; rfl

theorem sigmaAt_fixes_ground (p : List Bool) :
    sigmaAt p .ground = .ground := rfl

theorem sigmaAt_ne_id (p : List Bool) :
    ∃ x, sigmaAt p x ≠ x := by
  refine ⟨.locus (p ++ [true]), ?_⟩
  rw [sigmaAt_swaps_forward]
  intro h
  have := InfObj.locus.inj h
  have := List.append_cancel_left this
  exact absurd this (by decide)

/-! ## Part 4: Self-Reference -/

/-- Subtree embedding: prepend a prefix to every path. -/
def subtreeEmbed (prefix_ : List Bool) : InfObj → InfObj
  | .ground => .ground
  | .locus q => .locus (prefix_ ++ q)
  | .mark q => .mark (prefix_ ++ q)
  | .boundary q => .boundary (prefix_ ++ q)

theorem subtreeEmbed_preserves_kind (prefix_ : List Bool) :
    ∀ x, infKind (subtreeEmbed prefix_ x) = infKind x
  | .ground => rfl
  | .locus _ => rfl
  | .mark _ => rfl
  | .boundary _ => rfl

private theorem append_nil_length_not_gt (p : List Bool) :
    ¬((p ++ []).length > p.length) := by
  rw [list_length_append]
  exact Nat.lt_irrefl _

/-- The boundary flip commutes with subtree embedding: flipping at
    a prefix after embedding equals embedding after flipping at the
    root. The symmetry is self-similar. -/
theorem sigmaAt_commutes_with_embed (prefix_ : List Bool) :
    ∀ x, sigmaAt prefix_ (subtreeEmbed prefix_ x) =
      subtreeEmbed prefix_ (sigmaAt [] x) := by
  intro x
  cases x with
  | ground => rfl
  | locus q =>
    cases q with
    | nil =>
      show (if (prefix_ ++ []).length > prefix_.length ∧
              (prefix_ ++ []).take prefix_.length = prefix_
            then InfObj.locus (prefix_ ++ flipFirst ((prefix_ ++ []).drop prefix_.length))
            else InfObj.locus (prefix_ ++ [])) =
           InfObj.locus (prefix_ ++ [])
      rw [if_neg (by intro ⟨h, _⟩; exact append_nil_length_not_gt prefix_ h)]
    | cons b rest =>
      show (if (prefix_ ++ (b :: rest)).length > prefix_.length ∧
              (prefix_ ++ (b :: rest)).take prefix_.length = prefix_
            then InfObj.locus (prefix_ ++ flipFirst ((prefix_ ++ (b :: rest)).drop prefix_.length))
            else InfObj.locus (prefix_ ++ (b :: rest))) =
           InfObj.locus (prefix_ ++ ([] ++ flipFirst ((b :: rest).drop 0)))
      rw [if_pos ⟨append_cons_length_gt prefix_ b rest, List.take_left⟩,
          List.drop_left, List.drop_zero, List.nil_append]
  | mark q =>
    cases q with
    | nil =>
      show (if (prefix_ ++ []).length > prefix_.length ∧
              (prefix_ ++ []).take prefix_.length = prefix_
            then InfObj.mark (prefix_ ++ flipFirst ((prefix_ ++ []).drop prefix_.length))
            else InfObj.mark (prefix_ ++ [])) =
           InfObj.mark (prefix_ ++ [])
      rw [if_neg (by intro ⟨h, _⟩; exact append_nil_length_not_gt prefix_ h)]
    | cons b rest =>
      show (if (prefix_ ++ (b :: rest)).length > prefix_.length ∧
              (prefix_ ++ (b :: rest)).take prefix_.length = prefix_
            then InfObj.mark (prefix_ ++ flipFirst ((prefix_ ++ (b :: rest)).drop prefix_.length))
            else InfObj.mark (prefix_ ++ (b :: rest))) =
           InfObj.mark (prefix_ ++ ([] ++ flipFirst ((b :: rest).drop 0)))
      rw [if_pos ⟨append_cons_length_gt prefix_ b rest, List.take_left⟩,
          List.drop_left, List.drop_zero, List.nil_append]
  | boundary q =>
    cases q with
    | nil =>
      show (if (prefix_ ++ []).length > prefix_.length ∧
              (prefix_ ++ []).take prefix_.length = prefix_
            then InfObj.boundary (prefix_ ++ flipFirst ((prefix_ ++ []).drop prefix_.length))
            else InfObj.boundary (prefix_ ++ [])) =
           InfObj.boundary (prefix_ ++ [])
      rw [if_neg (by intro ⟨h, _⟩; exact append_nil_length_not_gt prefix_ h)]
    | cons b rest =>
      show (if (prefix_ ++ (b :: rest)).length > prefix_.length ∧
              (prefix_ ++ (b :: rest)).take prefix_.length = prefix_
            then InfObj.boundary (prefix_ ++ flipFirst ((prefix_ ++ (b :: rest)).drop prefix_.length))
            else InfObj.boundary (prefix_ ++ (b :: rest))) =
           InfObj.boundary (prefix_ ++ ([] ++ flipFirst ((b :: rest).drop 0)))
      rw [if_pos ⟨append_cons_length_gt prefix_ b rest, List.take_left⟩,
          List.drop_left, List.drop_zero, List.nil_append]

/-! ## Part 5: The ℤ₂ Limitation -/

/-- No function on Bool squares to negation. The binary tree supports
    half-turns (flipFirst) but not quarter-turns. This is the left arm
    of the diamond: without Transit, the observer cannot double. -/
theorem discrete_wall : ∀ (g : Bool → Bool), ¬(∀ b, g (g b) = !b) := by
  intro g h
  have ht := h true
  have hf := h false
  match hgt : g true, hgf : g false with
  | true, _ =>
    rw [hgt, hgt] at ht
    exact absurd ht (by decide)
  | false, true =>
    rw [hgt, hgf] at ht
    exact absurd ht (by decide)
  | false, false =>
    rw [hgf, hgf] at hf
    exact absurd hf (by decide)

private theorem list_length_one {l : List Bool} (h : l.length = 1) : ∃ b : Bool, l = [b] := by
  cases l with
  | nil => nomatch h
  | cons b rest =>
    cases rest with
    | nil => exact ⟨b, rfl⟩
    | cons _ _ => exact absurd (Nat.succ.inj h) (fun h2 => nomatch h2)

/-- The quarter-turn impossibility extends to paths of any length:
    no length-preserving function on List Bool squares to flipFirst.
    Strengthens discrete_wall from Bool to List Bool. -/
theorem no_quarter_turn :
    ¬∃ (g : List Bool → List Bool),
      (∀ s, s ≠ [] → g (g s) = flipFirst s) ∧
      (∀ s, (g s).length = s.length) ∧
      (g [] = []) := by
  intro ⟨g, hsq, hlen, hempty⟩
  have hlen1 : ∀ b : Bool, (g [b]).length = 1 := fun b => hlen [b]
  have hform : ∀ b : Bool, ∃ c : Bool, g [b] = [c] :=
    fun b => list_length_one (hlen1 b)
  obtain ⟨ct, hct⟩ := hform true
  obtain ⟨cf, hcf⟩ := hform false
  have hsq_true := hsq [true] (fun h => nomatch h)
  rw [hct] at hsq_true
  have hsq_false := hsq [false] (fun h => nomatch h)
  rw [hcf] at hsq_false
  -- hsq_true : g [ct] = [false]
  -- hsq_false : g [cf] = [true]
  cases ct with
  | true =>
    rw [hct] at hsq_true
    exact absurd hsq_true (by decide)
  | false =>
    rw [hcf] at hsq_true
    have hcf_val : cf = false := List.cons.inj hsq_true |>.1
    rw [hcf_val] at hsq_false
    rw [hcf, hcf_val] at hsq_false
    exact absurd hsq_false (by decide)

/-! ## Part 6: Ground Reversal -/

theorem sigma_reverses_ground (p : List Bool)
    (h : ∀ b ∈ p, b = true) :
    infMem .ground (.locus (p ++ [true])) ∧
    ¬infMem .ground (.locus (p ++ [false])) := by
      constructor
      · intro b hb
        cases mem_append_ax hb with
        | inl h' => exact h b h'
        | inr h' => exact mem_singleton_ax h'
      · intro h'
        have := h' false (mem_of_mem_right_ax (List.Mem.head _))
        exact absurd this (by decide)

/-- The boundary flip reverses polarity: the true-child mark is
    positive and the false-child mark is negative at every depth. -/
theorem sigma_flips_sign (n : ℕ) :
    infModel.Positive (.mark (List.replicate n true ++ [true])) ∧
    infModel.Negative (.mark (List.replicate n true ++ [false])) := by
  constructor
  · refine ⟨rfl, ⟨InfObj.locus (List.replicate n true ++ [true]), rfl⟩, ?_⟩
    exact ⟨InfObj.ground, rfl, by
      show ∀ b ∈ (List.replicate n true ++ [true]) ++ [true], b = true
      intro b hb
      cases mem_append_ax hb with
      | inl h =>
        cases mem_append_ax h with
        | inl h' => exact replicate_true_all n b h'
        | inr h' => exact mem_singleton_ax h'
      | inr h => exact mem_singleton_ax h⟩
  · refine ⟨rfl, ⟨InfObj.locus (List.replicate n true ++ [false]), rfl⟩, ?_⟩
    intro ⟨x, hkind, hmem⟩
    cases x with
    | ground =>
      show False
      have hmem' : ∀ b ∈ (List.replicate n true ++ [false]) ++ [true], b = true := hmem
      have : false ∈ (List.replicate n true ++ [false]) ++ [true] :=
        mem_of_mem_left_ax (mem_of_mem_right_ax (List.Mem.head _))
      exact absurd (hmem' false this) (by decide)
    | locus _ => exact absurd (show ObjKind.locus = ObjKind.ground from hkind) (by decide)
    | mark _ => exact absurd (show ObjKind.mark = ObjKind.ground from hkind) (by decide)
    | boundary _ => exact absurd (show ObjKind.boundary = ObjKind.ground from hkind) (by decide)

end OUSymmetry
