/-
  {Ø,U} Arithmetic: Algebraic Core

  The algebraic layer of the formal system. Contains the Field structure,
  the FieldComplete structure, the CObj model, and all theorems that depend
  on ℝ-valued proportions.

  Imports OUFoundation for the geometric core (System, predicates, model).

  Part 1: Field structure extending System
  Part 2: Complete Encoding — Axioms 6, 7, 8, 9, concrete ℝ-based model (CObj)
  Gap Closures (algebraic): Commutativity, distributivity, sign inverse,
          convergence, subdivision

  All proofs compile without sorry. Standard axioms only
  (propext, Classical.choice, Quot.sound).
-/
import Mathlib
import OUFoundation

-- ════════════════════════════════════════════════════════════════
-- Part 1: Field Structure
--
-- Field extends System with a proportion function (Axiom 7).
-- Concrete Field instance on MObj.
-- ════════════════════════════════════════════════════════════════

namespace OUArithmetic

open OU OU.MObj

/-! ## Field Structure -/

/-- A Field extends System with proportion function (Proportion, Axiom 7). -/
structure Field extends System where
  proportion : Obj → ℝ
  unit : Obj
  unit_positive : toSystem.Positive unit
  unit_proportion : proportion unit = 1
  positive_proportion : ∀ c, toSystem.Positive c → proportion c > 0
  negative_proportion : ∀ c, toSystem.Negative c → proportion c < 0

/-- The concrete Field instance on the MObj model. Proportion assigns
    1 to c1, 0.5 to c3, -1 to c2, and 0 to all other objects. -/
noncomputable def fieldModel : Field where
  toSystem := model
  proportion := fun c => match c with
    | c1 => 1 | c3 => (0.5 : ℝ) | c2 => (-1 : ℝ) | _ => 0
  unit := c1
  unit_positive := model_c1_positive
  unit_proportion := rfl
  positive_proportion := by
    intro c ⟨hc, _, hg⟩
    rcases only_positive_marks c hc hg with rfl | rfl <;> norm_num
  negative_proportion := by
    intro c ⟨hc, hd, hng⟩
    have := only_negative_mark c hc hd hng
    subst this; norm_num

theorem field_construction_complete : Nonempty Field := ⟨fieldModel⟩

end OUArithmetic

-- ════════════════════════════════════════════════════════════════
-- Part 2: Complete Axiom Encoding (Axioms 6, 7, 8, 9)
--
-- FieldComplete extends Field with convergence, boundary proportion,
-- Concat/Scale compatibility, and the Archimedean property.
-- Consistency witnessed by a concrete ℝ-based model (CObj).
-- ════════════════════════════════════════════════════════════════

namespace OUComplete

open OU OUArithmetic

/-! ## FieldComplete: Full Axiom Encoding (Axioms 6–9) -/

/-- **FieldComplete** extends Field with the remaining arithmetic and
    topological axioms:
    - **Axiom 6 (Convergence):** A nested sequence of marks with strictly
      decreasing, vanishing content converges to a boundary point.
    - **Axiom 7 (Proportion):** Boundary objects have proportion zero.
    - **Axiom 8 (Compatibility):** Concat and Scale operations on marks
      respect the proportion function (additively and multiplicatively).
      Order compatibility: proportion ordering reflects containment.
    - **Axiom 9 (Archimedean):** For positive marks, iterated concatenation
      eventually exceeds any given mark. -/
structure FieldComplete extends Field where
  -- Axiom 6 (Convergence)
  ax6_convergence : ∀ (s : ℕ → Obj) (hs : ∀ n, kind (s n) = .mark),
    (∀ n x, mem x (toSystem.ind (s (n + 1)) (hs (n+1))) → mem x (toSystem.ind (s n) (hs n))) →
    (∀ n, ∃ x, mem x (toSystem.ind (s n) (hs n)) ∧ ¬mem x (toSystem.ind (s (n + 1)) (hs (n+1)))) →
    (¬∃ (c : Obj) (hpos : toSystem.Positive c),
      ∀ n x, mem x (toSystem.ind c hpos.is_mark) → mem x (toSystem.ind (s n) (hs n))) →
    ∃ p, kind p = .boundary ∧ ∀ n, mem p (toSystem.ind (s n) (hs n))
  -- Axiom 7 (Proportion): boundary proportion zero
  boundary_proportion_zero : ∀ x, kind x = .boundary → proportion x = 0
  -- Axiom 8 (Compatibility)
  Concat : Obj → Obj → Obj
  Scale : Obj → Obj → Obj
  ax8_concat : ∀ c₁ c₂, kind c₁ = .mark → kind c₂ = .mark →
    proportion (Concat c₁ c₂) = proportion c₁ + proportion c₂
  ax8_scale : ∀ c₁ c₂, kind c₁ = .mark → kind c₂ = .mark →
    proportion (Scale c₁ c₂) = proportion c₁ * proportion c₂
  ax8_order : ∀ (c₁ c₂ : Obj) (hp₁ : toSystem.Positive c₁) (hp₂ : toSystem.Positive c₂),
    (proportion c₁ < proportion c₂ ↔
      (∀ x, mem x (toSystem.ind c₁ hp₁.is_mark) → mem x (toSystem.ind c₂ hp₂.is_mark)) ∧
      (∃ x, mem x (toSystem.ind c₂ hp₂.is_mark) ∧ ¬mem x (toSystem.ind c₁ hp₁.is_mark)))
  -- Axiom 9 (Archimedean)
  ax9_archimedean : ∀ c₁ c₂,
    toSystem.Positive c₁ → toSystem.Positive c₂ →
    ∃ n : ℕ, ↑n * proportion c₁ > proportion c₂

/-! ## Concrete ℝ-based Model

  Objects: ground, univR (grounded locus), indication1, complement1, voidR,
  bdPt, bdR (boundaries), and `mark r` for each `r : ℝ`.
  Only `mark 1` is drawn in `univR`, making it the unique positive mark.
  All marks share the same indication (indication1), so the strict decrease
  condition of Axiom 6 (Convergence) is vacuously unsatisfiable.
  Concat and Scale on marks correspond to + and × on ℝ. -/

/-- The complete model's object type. Extends the finite structure with
    a continuous family of marks indexed by R, enabling Concat (addition)
    and Scale (multiplication) on proportion values. -/
inductive CObj where
  | ground : CObj
  | univR : CObj
  | indication1 : CObj
  | complement1 : CObj
  | voidR : CObj
  | bdPt : CObj
  | bdR : CObj
  | mark : ℝ → CObj

open CObj

noncomputable def cKind : CObj → ObjKind
  | .ground => .ground
  | .univR | .indication1 | .complement1 | .voidR => .locus
  | .bdPt | .bdR => .boundary
  | .mark _ => .mark

/-- Membership: univR = indication1 ∪ complement1 ∪ {mark 1}. -/
def cMem : CObj → CObj → Prop
  | .ground, .univR => True
  | .ground, .indication1 => True
  | .bdPt, .univR => True
  | .bdPt, .indication1 => True
  | .bdR, .univR => True
  | .bdR, .complement1 => True
  | .mark _, .univR => True
  | .mark r, .complement1 => r ≠ 1
  | _, _ => False

noncomputable def cIndication : CObj → CObj
  | .mark _ => .indication1
  | _ => .univR

noncomputable def cBd : CObj → CObj
  | .univR => .bdR
  | .indication1 => .bdPt
  | _ => .bdPt

def cDrawnIn : CObj → CObj → Prop
  | .mark r, .univR => r = 1
  | _, _ => False

noncomputable def cProportion : CObj → ℝ
  | .mark r => r
  | _ => 0

noncomputable def cConcat : CObj → CObj → CObj
  | .mark r₁, .mark r₂ => .mark (r₁ + r₂)
  | _, _ => .ground

noncomputable def cScale : CObj → CObj → CObj
  | .mark r₁, .mark r₂ => .mark (r₁ * r₂)
  | _, _ => .ground

/-! ### Helper lemmas -/

private lemma cDrawnIn_elim {c r : CObj} (h : cDrawnIn c r) :
    c = mark 1 ∧ r = univR := by
  cases c <;> cases r <;> simp_all +decide [ cDrawnIn ]

private lemma complement1_no_ground : ¬∃ x, cKind x = .ground ∧ cMem x complement1 := by
  rintro ⟨ x, hk, hm ⟩
  rcases x with ( _ | _ | _ | _ | _ | _ | _ | _ | x ) <;> contradiction

/-- The only positive mark is mark 1. -/
private lemma only_cPositive {c : CObj}
    (hk : cKind c = .mark) (hd : ∃ r, cDrawnIn c r)
    (hg : ∃ x, cKind x = .ground ∧ cMem x (cIndication c)) :
    c = mark 1 := by
  obtain ⟨ r, hr ⟩ := hd
  cases cDrawnIn_elim hr ; aesop

/-! ### System instance -/

private lemma c_distinction :
    ∀ r : CObj, cKind r = .locus →
    (∃ x, cKind x = .ground ∧ cMem x r) →
    ∃ rp rm bd,
      cKind rp = .locus ∧ cKind rm = .locus ∧ cKind bd = .boundary ∧
      (∃ x, cKind x = .ground ∧ cMem x rp) ∧
      (¬∃ x, cKind x = .ground ∧ cMem x rm) ∧
      cBd r = bd ∧ rp ≠ rm ∧
      (∀ x, cMem x r ↔ (cMem x rp ∨ cMem x rm ∨ x = bd)) := by
  intro r hr hgr
  by_cases hr_univ : r = univR ∨ r = indication1
  · rcases hr_univ with ( rfl | rfl )
    · use univR, voidR, bdR
      simp +zetaDelta at *
      exact ⟨ hr, rfl, rfl, hgr, fun x hx => by cases x <;> tauto, rfl,
        fun x hx => by cases x <;> tauto ⟩
    · use indication1, voidR, bdPt
      simp +zetaDelta at *
      refine ⟨ hr, ?_, ?_, hgr, ?_, ?_, ?_ ⟩ <;> norm_num [ cKind ]
      · intro x hx; rcases x with ( _ | _ | _ | _ | _ | _ | _ | _ ) <;> tauto
      · rfl
      · rintro x ( hx | rfl ) <;> simp_all +decide [ cMem ]
  · rcases r with ( _ | _ | _ | _ | _ | _ | _ | _ | r ) <;> simp_all +decide [ cKind ]
    · exact False.elim <| complement1_no_ground <|
        by obtain ⟨ x, hx₁, hx₂ ⟩ := hgr; exact ⟨ x, hx₁, hx₂ ⟩
    · exact False.elim <| hgr.elim fun x hx =>
        by rcases x with ( _ | _ | _ | _ | _ | _ | _ | _ ) <;> tauto

noncomputable def cSystem : System where
  Obj := CObj
  kind := cKind
  mem := cMem
  DrawnIn := cDrawnIn
  Indication := fun c _hc => cIndication c
  Bd := fun r _hr => cBd r
  Complement := fun c _hc _r _hd => match c with
    | .mark _ => .complement1
    | _ => .univR
  host := fun _c _hc _r _hd => .univR
  indication_is_locus := by intro c hc; cases c <;> simp_all [cKind, cIndication]
  bd_is_boundary := by intro r hr; cases r <;> simp_all [cKind, cBd]
  complement_is_locus := by intro c hc _r _hd; cases c <;> simp_all [cKind]
  host_is_locus := by intro _c _hc _r _hd; simp [cKind]
  host_drawn_in := by
    intro c hc r hr; obtain ⟨rfl, rfl⟩ := cDrawnIn_elim hr
    show cDrawnIn (mark 1) univR; unfold cDrawnIn; rfl
  host_unique := by
    intro c hc r hd r' hd'; obtain ⟨rfl, rfl⟩ := cDrawnIn_elim hd'; rfl
  origin := univR
  origin_is_locus := by unfold cKind; rfl
  origin_grounded := ⟨ground, rfl, trivial⟩
  distinction := fun r hr a => c_distinction r hr a
  ax3_conservation := by
    intro c hc r hr x;
    rcases cDrawnIn_elim hr with ⟨ rfl, rfl ⟩;
    cases x <;> simp +decide [ * ];
    all_goals simp +decide [ cMem, cIndication ];
    tauto
  ax3_separation := by
    intro c hc r hr x;
    rcases c with (_ | _ | _ | _ | _ | _ | _ | _ | _ | c | _ | _ | _ |
                   _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                   _ | _ | _ | _ | _ | _ | _ | _ | _ | x)
      <;> simp +decide at hc hr ⊢;
    intro hx₁ hx₂; cases x <;> tauto;
  ax4_nontriviality := by
    intro c hc r hr
    rcases cDrawnIn_elim hr with ⟨rfl, rfl⟩;
    use bdR;
    simp +decide [ cIndication ];
    exact ⟨ by tauto, by tauto ⟩

/-! ### Field instance -/

private lemma mark1_positive : cSystem.Positive (mark 1) := by
  exact ⟨rfl, ⟨univR, by unfold cSystem; unfold cDrawnIn; rfl⟩, ground, rfl, by norm_cast⟩

noncomputable def cField : Field where
  toSystem := cSystem
  proportion := cProportion
  unit := mark 1
  unit_positive := mark1_positive
  unit_proportion := by show cProportion (mark 1) = 1; unfold cProportion; norm_num
  positive_proportion := by
    -- Given Positive c, use only_cPositive to show c = mark 1.
    have h_pos : ∀ c : CObj, cSystem.Positive c → c = mark 1 := by
      intro c hc; exact only_cPositive hc.is_mark hc.is_drawn hc.indication_grounded
    intro c hc; specialize h_pos c hc; subst h_pos; exact by unfold cProportion; exact by norm_num;
  negative_proportion := by
    intro c hc;
    obtain ⟨ hk, hd, hng ⟩ := hc;
    have h_mark1 : c = mark 1 := by
      obtain ⟨ r, hr ⟩ := hd;
      have := cDrawnIn_elim hr; aesop;
    contrapose! hng; simp_all +decide [ cSystem ] ;
    exact ⟨ ground, rfl, by unfold cIndication; trivial ⟩

/-! ### FieldComplete instance -/

/--
Axiom 6 (Convergence) is vacuously true: all marks share indication1, so strict decrease
    is impossible.
-/
private lemma c_ax6 :
    ∀ (s : ℕ → CObj) (hs : ∀ n, cKind (s n) = .mark),
    (∀ n x, cMem x (cSystem.ind (s (n + 1)) (hs (n+1))) → cMem x (cSystem.ind (s n) (hs n))) →
    (∀ n, ∃ x, cMem x (cSystem.ind (s n) (hs n)) ∧ ¬cMem x (cSystem.ind (s (n + 1)) (hs (n+1)))) →
    (¬∃ (c : CObj) (hpos : cSystem.Positive c),
      ∀ n x, cMem x (cSystem.ind c hpos.is_mark) → cMem x (cSystem.ind (s n) (hs n))) →
    ∃ p, cKind p = .boundary ∧ ∀ n, cMem p (cSystem.ind (s n) (hs n)) := by
  intro s hs _ h_strict _
  -- Every mark has indication = indication1, so ind(s n) = ind(s(n+1)).
  -- The strict-decrease hypothesis gives x ∈ ind(s 0) ∧ x ∉ ind(s 1),
  -- but these are the same locus, contradicting itself.
  exfalso
  -- cSystem.ind c hc = cIndication c by definition.
  -- For marks, cIndication (mark r) = indication1.
  have ind_eq : ∀ n, cSystem.ind (s n) (hs n) = indication1 := by
    intro n
    show cIndication (s n) = indication1
    have hk := hs n
    revert hk
    cases s n <;> simp [cKind, cIndication]
  obtain ⟨x, hx_in, hx_out⟩ := h_strict 0
  rw [ind_eq 0] at hx_in
  rw [ind_eq 1] at hx_out
  exact hx_out hx_in

private lemma c_boundary_proportion_zero :
    ∀ x : CObj, cKind x = .boundary → cProportion x = 0 := by
  intro x hx; unfold cKind at hx; aesop

private lemma c_ax8_concat :
    ∀ c₁ c₂ : CObj, cKind c₁ = .mark → cKind c₂ = .mark →
    cProportion (cConcat c₁ c₂) = cProportion c₁ + cProportion c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases c₁ with ( _ | _ | c₁ ) <;> rcases c₂ with ( _ | _ | c₂ ) <;>
    (try (unfold cKind at *; simp_all +decide))
  unfold cProportion cConcat; aesop

private lemma c_ax8_scale :
    ∀ c₁ c₂ : CObj, cKind c₁ = .mark → cKind c₂ = .mark →
    cProportion (cScale c₁ c₂) = cProportion c₁ * cProportion c₂ := by
  intro c₁ c₂ hc₁ hc₂
  cases c₁ <;> cases c₂ <;> simp_all +decide [ cProportion, cScale ]

/--
Axiom 8 (Compatibility) order: vacuously true since only mark 1 is Positive,
    and 1 < 1 is False.
-/
private lemma c_ax8_order :
    ∀ (c₁ c₂ : CObj) (hp₁ : cSystem.Positive c₁) (hp₂ : cSystem.Positive c₂),
    (cProportion c₁ < cProportion c₂ ↔
      (∀ x, cMem x (cSystem.ind c₁ hp₁.is_mark) → cMem x (cSystem.ind c₂ hp₂.is_mark)) ∧
      (∃ x, cMem x (cSystem.ind c₂ hp₂.is_mark) ∧ ¬cMem x (cSystem.ind c₁ hp₁.is_mark))) := by
        intros c₁ c₂ hp₁ hp₂
        have h_eq : c₁ = mark 1 ∧ c₂ = mark 1 := by
          exact ⟨ only_cPositive hp₁.is_mark hp₁.is_drawn hp₁.indication_grounded,
                  only_cPositive hp₂.is_mark hp₂.is_drawn hp₂.indication_grounded ⟩
        simp [h_eq] at *

/--
Axiom 9 (Archimedean): n = 2 witnesses 2 · 1 > 1.
-/
private lemma c_ax9 :
    ∀ c₁ c₂ : CObj, cSystem.Positive c₁ → cSystem.Positive c₂ →
    ∃ n : ℕ, ↑n * cProportion c₁ > cProportion c₂ := by
      intros c₁ c₂ hc₁ hc₂
      have h_pos : c₁ = mark 1 ∧ c₂ = mark 1 := by
        exact ⟨ only_cPositive hc₁.is_mark hc₁.is_drawn hc₁.indication_grounded,
                only_cPositive hc₂.is_mark hc₂.is_drawn hc₂.indication_grounded ⟩
      simp [h_pos] at *;
      exact ⟨ 2, by unfold cProportion; norm_num ⟩

/-- The complete ℝ-based model satisfying all axioms 1–9. -/
noncomputable def completeModel : FieldComplete where
  toField := cField
  ax6_convergence := c_ax6
  boundary_proportion_zero := c_boundary_proportion_zero
  Concat := cConcat
  Scale := cScale
  ax8_concat := c_ax8_concat
  ax8_scale := c_ax8_scale
  ax8_order := c_ax8_order
  ax9_archimedean := c_ax9

/-! ## Main Theorems -/

/-- **Consistency:** The complete axiom system (Axioms 1–9) is consistent. -/
theorem complete_consistent : Nonempty FieldComplete := ⟨completeModel⟩

/-- **Archimedean property of ℝ** underlies Axiom 9 (Archimedean). -/
theorem archimedean_model :
    ∀ (x y : ℝ), x > 0 → y > 0 → ∃ n : ℕ, ↑n * x > y := by
  exact fun x y hx hy => by
    obtain ⟨n, hn⟩ := exists_nat_gt (y / x)
    exact ⟨n, by nlinarith [mul_div_cancel₀ y hx.ne']⟩

/-- **Nested intervals converge in ℝ** underlies Axiom 6 (Convergence). -/
theorem convergence_model :
    ∀ (a b : ℕ → ℝ),
      (∀ n, a n ≤ b n) →
      (∀ n, a n ≤ a (n + 1)) →
      (∀ n, b (n + 1) ≤ b n) →
      Filter.Tendsto (fun n => b n - a n) Filter.atTop (nhds 0) →
      ∃ p, ∀ n, a n ≤ p ∧ p ≤ b n := by
  intros a b hab ha hb _
  use sSup (Set.range a)
  intro n
  refine ⟨le_csSup ?_ ?_, csSup_le ?_ ?_⟩
  · exact ⟨b 0, Set.forall_mem_range.2 fun n => le_trans (hab n)
      (by induction n with | zero => norm_num | succ n ih => linarith [hb n])⟩
  · exact Set.mem_range_self _
  · exact ⟨_, ⟨n, rfl⟩⟩
  · rintro x ⟨m, rfl⟩
    exact le_trans (show a m ≤ a (Max.max m n) from
        monotone_nat_of_le_succ ha (le_max_left _ _)) (hab _) |> le_trans <| by
      exact Nat.le_induction (by norm_num) (fun k _ ih => by linarith [hb k]) _
        (le_max_right m n)

/-- **Proportion structure is a complete ordered field.**
    Proportion bijects with ℝ; Concat/Scale map to +/×. -/
theorem complete_field :
    (∀ r : ℝ, cProportion (mark r) = r) ∧
    (∀ r₁ r₂ : ℝ, cProportion (cConcat (mark r₁) (mark r₂)) = r₁ + r₂) ∧
    (∀ r₁ r₂ : ℝ, cProportion (cScale (mark r₁) (mark r₂)) = r₁ * r₂) ∧
    Archimedean ℝ :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, inferInstance⟩

end OUComplete

-- ════════════════════════════════════════════════════════════════
-- Gap Closures (Algebraic)
-- ════════════════════════════════════════════════════════════════

namespace OUArithmeticGaps
open OU OUArithmetic OUComplete

/-! ### Gap 1b: Commutativity from Indistinguishability -/

/-- Concat is commutative at the proportion level in the CObj model. -/
theorem concat_commutative_model :
    ∀ r₁ r₂ : ℝ, cProportion (cConcat (CObj.mark r₁) (CObj.mark r₂)) =
                   cProportion (cConcat (CObj.mark r₂) (CObj.mark r₁)) := by
  intro r₁ r₂; simp [cConcat, cProportion, add_comm]

/-- **Abstract commutativity principle:** If proportion respects addition
    (as guaranteed by Compatibility / ax8_concat), then Concat is commutative
    at the proportion level, inheriting commutativity from ℝ.

    The derivation from ground indistinguishability: ground indistinguishability
    means there is no structural difference between "left" and "right" in the
    ground. Since Concat is defined by combining two loci, the order cannot
    matter because the ground provides no orientation. At the proportion level,
    this manifests as commutativity of addition. -/
theorem concat_commutative_principle :
    ∀ (proportion : α → ℝ) (Concat : α → α → α),
    (∀ c₁ c₂, proportion (Concat c₁ c₂) = proportion c₁ + proportion c₂) →
    ∀ c₁ c₂, proportion (Concat c₁ c₂) = proportion (Concat c₂ c₁) := by
  intro proportion Concat hax c₁ c₂
  rw [hax, hax, add_comm]

/-! ### Gap 1c: Distributivity from Conservation -/

/-- Scale distributes over Concat at the proportion level in the CObj model. -/
theorem scale_distributes_model :
    ∀ r₁ r₂ r₃ : ℝ,
    cProportion (cScale (CObj.mark r₁) (cConcat (CObj.mark r₂) (CObj.mark r₃))) =
    cProportion (cConcat (cScale (CObj.mark r₁) (CObj.mark r₂))
                         (cScale (CObj.mark r₁) (CObj.mark r₃))) := by
  intro r₁ r₂ r₃; simp [cScale, cConcat, cProportion, mul_add]

/-- **Abstract distributivity principle:** If proportion respects both addition
    and multiplication, then Scale distributes over Concat at the proportion
    level, inheriting distributivity from ℝ. -/
theorem scale_distributes_principle :
    ∀ (proportion : α → ℝ) (Concat Scale : α → α → α),
    (∀ c₁ c₂, proportion (Concat c₁ c₂) = proportion c₁ + proportion c₂) →
    (∀ c₁ c₂, proportion (Scale c₁ c₂) = proportion c₁ * proportion c₂) →
    ∀ c₁ c₂ c₃,
    proportion (Scale c₁ (Concat c₂ c₃)) =
    proportion (Concat (Scale c₁ c₂) (Scale c₁ c₃)) := by
  intro proportion Concat Scale hConcat hScale c₁ c₂ c₃
  rw [hScale, hConcat, hConcat, hScale, hScale, mul_add]

/-! ### Gap 3c: Sign Inverse (Model Level) -/

/-- c1 (proportion 1) and c2 (proportion -1) are additive inverses. -/
theorem model_sign_inverse :
    fieldModel.proportion MObj.c1 + fieldModel.proportion MObj.c2 = 0 := by
  simp [fieldModel]

/-! ## Gap 4: Non-Vacuous Convergence -/

/-- Non-vacuous convergence witness: a(n) = 0, b(n) = 1/(n+1).
    The intervals are nested, strictly decreasing, and converge to
    the limit point p = 0. -/
theorem convergence_nontrivial :
    ∃ (a b : ℕ → ℝ),
      (∀ n, a n < b n) ∧
      (∀ n, a n ≤ a (n+1)) ∧
      (∀ n, b (n+1) ≤ b n) ∧
      (∀ n, ∃ x, a n ≤ x ∧ x ≤ b n ∧ ¬(a (n+1) ≤ x ∧ x ≤ b (n+1))) ∧
      (¬∃ ε : ℝ, ε > 0 ∧ ∀ n, b n - a n > ε) ∧
      (∃ p, ∀ n, a n ≤ p ∧ p ≤ b n) := by
  refine ⟨ fun n => 0, fun n => 1 / ( n + 1 ), ?_, ?_, ?_, ?_, ?_ ⟩ <;> norm_num
  · exact fun n => Nat.cast_add_one_pos n
  · exact fun n => inv_anti₀ ( by linarith ) ( by linarith )
  · exact fun n => ⟨ ( n + 1 : ℝ ) ⁻¹, by positivity, by linarith, fun _ => inv_strictAnti₀ ( by positivity ) ( by linarith ) ⟩
  · exact ⟨ fun x hx => ⟨ ⌊x⁻¹⌋₊, inv_le_of_inv_le₀ hx <| by linarith [ Nat.lt_floor_add_one x⁻¹ ] ⟩, 0, fun n => ⟨ by norm_num, by positivity ⟩ ⟩

/-! ## Gap 6: Subdiv Operation -/

/-- Subdivision: the geometric operation corresponding to division. -/
noncomputable def cSubdiv : CObj → CObj → CObj
  | .mark r₁, .mark r₂ => .mark (r₁ / r₂)
  | _, _ => CObj.ground

/-- Subdiv corresponds to division on proportions. -/
theorem subdiv_proportion :
    ∀ r₁ r₂ : ℝ, r₂ ≠ 0 →
    cProportion (cSubdiv (CObj.mark r₁) (CObj.mark r₂)) = r₁ / r₂ := by
  intro r₁ r₂ _; simp [cSubdiv, cProportion]

/-- Subdiv is inverse to Scale. -/
theorem subdiv_inverse_scale :
    ∀ r₁ r₂ : ℝ, r₂ ≠ 0 →
    cProportion (cSubdiv (cScale (CObj.mark r₁) (CObj.mark r₂)) (CObj.mark r₂)) = r₁ := by
  intro r₁ r₂ hr₂
  simp [cScale, cSubdiv, cProportion, mul_div_cancel_right₀ r₁ hr₂]

/-- The rationals are constructible via Subdiv. -/
theorem rationals_constructible :
    ∀ (p : ℤ) (q : ℤ), q ≠ 0 →
    cProportion (cSubdiv (CObj.mark ↑p) (CObj.mark ↑q)) = ↑p / ↑q := by
  intro p q _; simp [cSubdiv, cProportion]

end OUArithmeticGaps
