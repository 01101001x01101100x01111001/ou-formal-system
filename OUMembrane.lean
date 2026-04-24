/-
  OUMembrane.lean — The Convergence Point

  OUMembrane is the convergence point of the dependency diamond.
  It imports both arms:
    - OUSymmetry   (left arm):  WITHOUT Transit, no square root of negation
    - OUTransformation (right arm): WITH Transit, one must exist

  It also provides the projection from ℝ into the binary tree,
  establishing resolution, compatibility, non-injectivity, and the
  asymptotic return property.

  The final theorem sqrt_neg_iff_transit states both arms together:
  Transit is necessary and sufficient for doubling.
-/
import OUSymmetry
import OUTransformation

namespace OUMembrane

/-! ## Part 1: The Projection -/

/-- Binary expansion of r ∈ [0,1], truncated to n bits. -/
noncomputable def project : ℕ → ℝ → List Bool
  | 0, _ => []
  | n + 1, r =>
    if r ≥ 1/2
    then true :: project n (2 * r - 1)
    else false :: project n (2 * r)

/-- Projection produces paths of the specified length. -/
theorem project_length (n : ℕ) (r : ℝ) :
    (project n r).length = n := by
  induction n generalizing r with
  | zero => simp [project]
  | succ n ih => simp only [project]; split <;> simp [ih]

/-! ## Part 2: Compatibility -/

/-- Truncating depth n+1 to n bits recovers depth n. -/
theorem project_compatible (n : ℕ) (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    (project (n + 1) r).take n = project n r := by
  induction n generalizing r with
  | zero => unfold project; split <;> simp [project]
  | succ n ih =>
    unfold project
    by_cases h : r ≥ 1/2
    · rw [if_pos h, if_pos h, List.take_succ_cons]
      congr 1
      exact ih (2 * r - 1) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [if_neg h, if_neg h, List.take_succ_cons]
      congr 1
      push_neg at h
      exact ih (2 * r) ⟨by linarith [hr.1], by linarith⟩

/-! ## Part 3: Resolution -/

private lemma half_abs (a b : ℝ) : |a - b| = |2*a - 2*b| / 2 := by
  rw [show 2*a - 2*b = 2*(a-b) from by ring, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
  ring

private lemma half_abs' (a b : ℝ) : |a - b| = |(2*a-1) - (2*b-1)| / 2 := by
  rw [show (2*a-1) - (2*b-1) = 2*(a-b) from by ring, abs_mul,
      abs_of_pos (by norm_num : (2:ℝ) > 0)]
  ring

/-- Same path at depth n implies distance at most 2⁻ⁿ. -/
theorem project_resolution (n : ℕ) (r₁ r₂ : ℝ)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < 1) (hr₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (h : project n r₁ = project n r₂) :
    |r₁ - r₂| ≤ (1 : ℝ) / 2 ^ n := by
  induction n generalizing r₁ r₂ with
  | zero =>
    simp
    rw [abs_le]; constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  | succ n ih =>
    unfold project at h
    by_cases h1 : r₁ ≥ 1/2 <;> by_cases h2 : r₂ ≥ 1/2
    · rw [if_pos h1, if_pos h2] at h
      have ih' := ih (2 * r₁ - 1) (2 * r₂ - 1)
        ⟨by linarith, by linarith [hr₁.2]⟩
        ⟨by linarith, by linarith [hr₂.2]⟩
        (List.cons_eq_cons.mp h).2
      rw [half_abs' r₁ r₂]
      calc |(2 * r₁ - 1) - (2 * r₂ - 1)| / 2 ≤ (1 / 2 ^ n) / 2 :=
            div_le_div_of_nonneg_right ih' (by norm_num)
        _ = 1 / 2 ^ (n + 1) := by rw [pow_succ]; ring
    · push_neg at h2
      rw [if_pos h1, if_neg (by linarith : ¬(r₂ ≥ 1/2))] at h
      exact absurd (List.cons_eq_cons.mp h).1 (by simp)
    · push_neg at h1
      rw [if_neg (by linarith : ¬(r₁ ≥ 1/2)), if_pos h2] at h
      exact absurd (List.cons_eq_cons.mp h).1 (by simp)
    · push_neg at h1 h2
      rw [if_neg (by linarith : ¬(r₁ ≥ 1/2)),
          if_neg (by linarith : ¬(r₂ ≥ 1/2))] at h
      have ih' := ih (2 * r₁) (2 * r₂)
        ⟨by linarith [hr₁.1], by linarith⟩
        ⟨by linarith [hr₂.1], by linarith⟩
        (List.cons_eq_cons.mp h).2
      rw [half_abs r₁ r₂]
      calc |2 * r₁ - 2 * r₂| / 2 ≤ (1 / 2 ^ n) / 2 :=
            div_le_div_of_nonneg_right ih' (by norm_num)
        _ = 1 / 2 ^ (n + 1) := by rw [pow_succ]; ring

/-! ## Part 4: The One-Way Property -/

private lemma two_pow_succ_ge_two (n : ℕ) : (2:ℝ) ≤ 2^(n+1) := by
  have : (2:ℝ)^(n+1) = 2 * 2^n := by ring
  linarith [show (1:ℝ) ≤ 2^n from by exact_mod_cast Nat.one_le_two_pow]

private lemma project_small (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hrn : r < 1 / 2^n) :
    project n r = List.replicate n false := by
  induction n generalizing r with
  | zero => simp [project]
  | succ n ih =>
    simp only [project]
    have h2sn_pos : (0:ℝ) < 2^(n+1) := by positivity
    have hlt : ¬(r ≥ 1/2) := by
      push_neg
      calc r < 1 / 2^(n+1) := hrn
        _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2sn_pos (by norm_num : (0:ℝ) < 2)]
          linarith [two_pow_succ_ge_two n]
    rw [if_neg hlt, List.replicate_succ]; congr 1
    apply ih (2 * r) (by linarith)
    have h2n_pos : (0:ℝ) < 2^n := by positivity
    rw [lt_div_iff₀ h2n_pos]
    rw [pow_succ, show (2:ℝ)^n * 2 = 2 * 2^n from by ring] at hrn
    rw [lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) h2n_pos)] at hrn
    linarith

/-- The projection is not injective at any positive depth. -/
theorem project_not_injective (n : ℕ) (_ : 0 < n) :
    ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
    r₁ ≠ r₂ ∧ project n r₁ = project n r₂ := by
  have h2n_pos : (0:ℝ) < 2^(n+1) := by positivity
  have h2n_pos' : (0:ℝ) < 2^n := by positivity
  have hr2 : (0:ℝ) < 1 / 2^(n+1) := div_pos one_pos h2n_pos
  have hr2_lt : (1:ℝ) / 2^(n+1) < 1 := by
    rw [div_lt_one h2n_pos]; linarith [two_pow_succ_ge_two n]
  have hr2_lt_n : (1:ℝ) / 2^(n+1) < 1 / 2^n := by
    rw [div_lt_div_iff₀ h2n_pos h2n_pos']
    have : (2:ℝ)^(n+1) = 2 * 2^n := by ring
    linarith
  refine ⟨0, 1 / 2^(n+1), le_refl 0, by norm_num, le_of_lt hr2, hr2_lt,
    ne_of_lt hr2, ?_⟩
  rw [project_small n 0 (le_refl 0) (by positivity)]
  exact (project_small n (1 / 2^(n+1)) (le_of_lt hr2) hr2_lt_n).symm

/-- No finite inverse exists. -/
theorem no_finite_inverse (n : ℕ) (hn : 0 < n) :
    ¬∃ (f : List Bool → ℝ),
      ∀ r, 0 ≤ r → r < 1 → f (project n r) = r := by
  intro ⟨f, hf⟩
  obtain ⟨r₁, r₂, hr₁_nn, hr₁_lt, hr₂_nn, hr₂_lt, hne, heq⟩ :=
    project_not_injective n hn
  exact hne (by rw [← hf r₁ hr₁_nn hr₁_lt, ← hf r₂ hr₂_nn hr₂_lt, heq])

/-! ## Part 5: The Asymptotic Return -/

/-- Resolution converges to zero. -/
theorem resolution_converges :
    Filter.Tendsto (fun n => (1 : ℝ) / 2 ^ n)
      Filter.atTop (nhds 0) := by
  have : (fun n => (1 : ℝ) / 2 ^ n) = (fun n => ((1:ℝ)/2) ^ n) := by
    ext n; rw [one_div, one_div, inv_pow]
  rw [this]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-- Agreement at all depths implies equality. -/
theorem asymptotic_return (r₁ r₂ : ℝ)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < 1) (hr₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (h : ∀ n, project n r₁ = project n r₂) :
    r₁ = r₂ := by
  by_contra hne
  have hpos : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun n => (1 : ℝ) / 2 ^ n) Filter.atTop (nhds 0) :=
    resolution_converges
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (|r₁ - r₂|) hpos
  have hN' := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2^N)] at hN'
  linarith [project_resolution N r₁ r₂ hr₁ hr₂ (h N)]

/-! ### Without and With

    OUMembrane is the convergence point of the dependency diamond.
    It sees both arms: OUSymmetry (without Transit) and
    OUTransformation (with Transit). -/

/-- Without Transit, no square root of negation exists.
    With Transit, one must exist. Transit is necessary and
    sufficient for doubling. The two arms of the diamond,
    stated together in the convergence point.

    Left arm (OUSymmetry): no Bool → Bool function squares to Bool.not.
    Right arm (OUTransformation): every TransitField provides an
    ℝ-linear endomorphism of ℝ² that squares to negation. -/
theorem sqrt_neg_iff_transit :
    -- Without: confined to one level
    (∀ (g : Bool → Bool), ¬(∀ b, g (g b) = !b)) ∧
    -- With: freed to the next level
    (∀ (_ : OUTransformation.TransitField),
      ∃ f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), f ∘ₗ f = -LinearMap.id) :=
  ⟨OUSymmetry.discrete_wall, OUTransformation.transit_provides_sqrt_neg⟩

end OUMembrane
