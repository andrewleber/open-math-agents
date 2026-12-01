import OMAReductions.R_Green17_green_17_variants_bklm_R1_H1_R1
import Mathlib

/-!
The restricted three-term progression theorem of Bhangale, Khot, Liu and Minzer.
The finite inverse theorem comes from Michael Lacey's Apache-2.0 formalization
in lacey-gatech/restricted-polynomials-lean, revision
3ec5e22b0bc08843a356104029f88730aaac961f, adapted to Lean 4.33.1.
The concrete ternary law and restriction-event proofs connect it to Open Math Agents'
merged Green 17 reduction and bounded-factor proof, blobs
4f1c0651caff7c83dbbdbc3bdfb8534aae8ead6a and aa590eeda3f6065ba5d7876f1d4994da8252185d.
The source distribution includes both projects' license and attribution files.
-/

section

/- Source module RestrictedPolynomials.FinProb -/
/-
# Finite probability distributions

`FinProb α` is a probability distribution on a finite set `α`. This structure is part of the meaning
of the frozen statements; like them, it was fixed before any proof work and has not changed since.
-/

section

noncomputable section

namespace RestrictedPolynomials

/-- A probability distribution on a finite set. -/
structure FinProb (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_eq_one : ∑ a, prob a = 1

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.TrackB.PathTrick -/
/-
# The path-trick walk (paper IV, Section 3)

Source: paper IV (`writeup_stability.tex`), L1740-1754 (path definition),
L1790-1796 (walk reversal and concatenation), L1907-1910 (constant word in the support).

Paper IV items: `definition-path-trick-walk`, `lem:reverse-embed` (step `constant-word-in-support`),
`lemma-path-definitions-agree` (step `walk-reversal-and-concatenation`).
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- `μ_Y(y)`, the `Γ`-marginal -/
def margY (μ : FinProb (X × Y × Z)) (y : Y) : ℝ := ∑ p with p.2.1 = y, μ.prob p
/-- `μ_Z(z)`, the `Φ`-marginal -/
def margZ (μ : FinProb (X × Y × Z)) (z : Z) : ℝ := ∑ p with p.2.2 = z, μ.prob p

/-- walk step `Γ → Φ` along an edge labelled `x`: weight `μ(x,y,z)/μ_Y(y)` -/
def stepYZ (μ : FinProb (X × Y × Z)) (x : X) : Matrix Y Z ℝ :=
  Matrix.of fun y z => μ.prob (x, y, z) / margY μ y
/-- walk step `Φ → Γ` along an edge labelled `x`: weight `μ(x,y,z)/μ_Z(z)` -/
def stepZY (μ : FinProb (X × Y × Z)) (x : X) : Matrix Z Y ℝ :=
  Matrix.of fun z y => μ.prob (x, y, z) / margZ μ z

/-- weight matrix of the odd-length walk `Γ → Φ` collecting labels `xs` (`ℓ` odd).
Off-domain values (wrong parity) of `walkYZ`/`walkYY` are junk and must not be used outside
parity hypotheses. -/
def walkYZ (μ : FinProb (X × Y × Z)) : List X → Matrix Y Z ℝ
  | [] => 0
  | [x] => stepYZ μ x
  | x₁ :: x₂ :: rest => (stepYZ μ x₁ * stepZY μ x₂) * walkYZ μ rest

/-- weight matrix of the even-length walk `Γ → Γ`.
Off-domain values (wrong parity) of `walkYZ`/`walkYY` are junk and must not be used outside
parity hypotheses. -/
def walkYY (μ : FinProb (X × Y × Z)) : List X → Matrix Y Y ℝ
  | x₁ :: x₂ :: rest => (stepYZ μ x₁ * stepZY μ x₂) * walkYY μ rest
  | _ => 1

/-- paper IV `definition-path-trick-walk`: unnormalised weight of `(x⃗, y, z)` under `μ_ℓ`.
Off-domain values (wrong parity) of `walkYZ`/`walkYY` are junk; use only under parity
hypotheses. -/
def pathWeight (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (_hℓ : Odd ℓ) (w : Fin ℓ → X) (y : Y) (z : Z) :
    ℝ :=
  margY μ y * walkYZ μ (List.ofFn w) y z

/- ### Auxiliary lemmas -/

lemma margY_nonneg (μ : FinProb (X × Y × Z)) (y : Y) : 0 ≤ margY μ y :=
  Finset.sum_nonneg fun p _ => μ.nonneg p

lemma margZ_nonneg (μ : FinProb (X × Y × Z)) (z : Z) : 0 ≤ margZ μ z :=
  Finset.sum_nonneg fun p _ => μ.nonneg p

lemma margY_eq_sum (μ : FinProb (X × Y × Z)) (y : Y) :
    margY μ y = ∑ x, ∑ z, μ.prob (x, y, z) := by
  unfold margY
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma margZ_eq_sum (μ : FinProb (X × Y × Z)) (z : Z) :
    margZ μ z = ∑ x, ∑ y, μ.prob (x, y, z) := by
  unfold margZ
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma sum_margY (μ : FinProb (X × Y × Z)) : ∑ y, margY μ y = 1 := by
  simp_rw [margY_eq_sum]
  rw [← μ.sum_eq_one, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

lemma prob_le_margY (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    μ.prob (x, y, z) ≤ margY μ y := by
  unfold margY
  exact Finset.single_le_sum (f := μ.prob) (fun p _ => μ.nonneg p)
    (by simp : (x, y, z) ∈ Finset.univ.filter (fun p : X × Y × Z => p.2.1 = y))

lemma prob_le_margZ (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    μ.prob (x, y, z) ≤ margZ μ z := by
  unfold margZ
  exact Finset.single_le_sum (f := μ.prob) (fun p _ => μ.nonneg p)
    (by simp : (x, y, z) ∈ Finset.univ.filter (fun p : X × Y × Z => p.2.2 = z))

lemma stepYZ_nonneg (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    0 ≤ stepYZ μ x y z :=
  div_nonneg (μ.nonneg _) (margY_nonneg μ y)

lemma stepZY_nonneg (μ : FinProb (X × Y × Z)) (x : X) (z : Z) (y : Y) :
    0 ≤ stepZY μ x z y :=
  div_nonneg (μ.nonneg _) (margZ_nonneg μ z)

lemma stepYZ_pos (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z} (h : μ.prob (x, y, z) ≠ 0) :
    0 < stepYZ μ x y z := by
  have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
  exact div_pos h0 (lt_of_lt_of_le h0 (prob_le_margY μ x y z))

lemma stepZY_pos (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z} (h : μ.prob (x, y, z) ≠ 0) :
    0 < stepZY μ x z y := by
  have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
  exact div_pos h0 (lt_of_lt_of_le h0 (prob_le_margZ μ x y z))

lemma margY_mul_stepYZ (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    margY μ y * stepYZ μ x y z = μ.prob (x, y, z) := by
  simp only [stepYZ, Matrix.of_apply]
  by_cases h : margY μ y = 0
  · have := prob_le_margY μ x y z
    have h2 := μ.nonneg (x, y, z)
    rw [h] at this ⊢
    simp; linarith
  · field_simp

lemma margZ_mul_stepZY (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    margZ μ z * stepZY μ x z y = μ.prob (x, y, z) := by
  simp only [stepZY, Matrix.of_apply]
  by_cases h : margZ μ z = 0
  · have := prob_le_margZ μ x y z
    have h2 := μ.nonneg (x, y, z)
    rw [h] at this ⊢
    simp; linarith
  · field_simp

lemma walkYZ_nonneg (μ : FinProb (X × Y × Z)) :
    ∀ (xs : List X) (y : Y) (z : Z), 0 ≤ walkYZ μ xs y z
  | [], y, z => by simp [walkYZ]
  | [x], y, z => by simpa [walkYZ] using stepYZ_nonneg μ x y z
  | x₁ :: x₂ :: rest, y, z => by
    rw [walkYZ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun y' _ => mul_nonneg ?_ (walkYZ_nonneg μ rest y' z)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _)

lemma sum_stepYZ_mul (μ : FinProb (X × Y × Z)) (g : Z → ℝ)
    (hg : ∀ z, 0 < margZ μ z → g z = 1) (y : Y) :
    ∑ x, ∑ z, stepYZ μ x y z * g z = if 0 < margY μ y then 1 else 0 := by
  have hterm : ∀ x z, stepYZ μ x y z * g z = μ.prob (x, y, z) / margY μ y := by
    intro x z
    by_cases h : μ.prob (x, y, z) = 0
    · simp [stepYZ, h]
    · have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
      rw [hg z (lt_of_lt_of_le h0 (prob_le_margZ μ x y z)), mul_one]; rfl
  simp_rw [hterm]
  simp_rw [← Finset.sum_div]
  rw [← margY_eq_sum]
  by_cases h : 0 < margY μ y
  · rw [if_pos h, div_self h.ne']
  · rw [if_neg h, (le_antisymm (not_lt.mp h) (margY_nonneg μ y))]; simp

lemma sum_stepZY_mul (μ : FinProb (X × Y × Z)) (g : Y → ℝ)
    (hg : ∀ y, 0 < margY μ y → g y = 1) (z : Z) :
    ∑ x, ∑ y, stepZY μ x z y * g y = if 0 < margZ μ z then 1 else 0 := by
  have hterm : ∀ x y, stepZY μ x z y * g y = μ.prob (x, y, z) / margZ μ z := by
    intro x y
    by_cases h : μ.prob (x, y, z) = 0
    · simp [stepZY, h]
    · have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
      rw [hg y (lt_of_lt_of_le h0 (prob_le_margY μ x y z)), mul_one]; rfl
  simp_rw [hterm]
  simp_rw [← Finset.sum_div]
  rw [← margZ_eq_sum]
  by_cases h : 0 < margZ μ z
  · rw [if_pos h, div_self h.ne']
  · rw [if_neg h, (le_antisymm (not_lt.mp h) (margZ_nonneg μ z))]; simp

lemma sum_fin_cons {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) :
    ∑ w, F w = ∑ x, ∑ w' : Fin n → X, F (Fin.cons x w') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) (fun p => F (Fin.cons p.1 p.2)) F
    (fun p => rfl)).symm

/-- Row sums of the odd-length walks. -/
lemma sum_walkYZ_row (μ : FinProb (X × Y × Z)) (m : ℕ) (y : Y) :
    ∑ w : Fin (2 * m + 1) → X, ∑ z, walkYZ μ (List.ofFn w) y z =
      if 0 < margY μ y then 1 else 0 := by
  induction m generalizing y with
  | zero =>
    change ∑ w : Fin 1 → X, ∑ z, walkYZ μ (List.ofFn w) y z = _
    have : ∀ w : Fin 1 → X, ∑ z, walkYZ μ (List.ofFn w) y z =
        ∑ z, stepYZ μ (w 0) y z * 1 := by
      intro w
      simp [List.ofFn_succ, walkYZ]
    simp_rw [this]
    rw [← sum_stepYZ_mul μ (fun _ => 1) (fun _ _ => rfl) y]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun w => by simp)
  | succ m ih =>
    change ∑ w : Fin (2 * m + 1 + 1 + 1) → X, ∑ z, walkYZ μ (List.ofFn w) y z = _
    rw [sum_fin_cons]
    have key : ∀ x₁ x₂ : X, ∑ w' : Fin (2 * m + 1) → X,
        ∑ z, walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') :
          Fin (2 * m + 1 + 1 + 1) → X)) y z =
        ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * (if 0 < margY μ y' then 1 else 0) := by
      intro x₁ x₂
      have h1 : ∀ (w' : Fin (2 * m + 1) → X) (z : Z),
          walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X)) y z =
          ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * walkYZ μ (List.ofFn w') y' z := by
        intro w' z
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [walkYZ, Matrix.mul_apply]
      simp_rw [h1]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z))]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [ih y']
    have h2 : ∀ x₁ : X, (∑ w'' : Fin (2 * m + 1 + 1) → X,
        ∑ z, walkYZ μ (List.ofFn (Fin.cons x₁ w'' : Fin (2 * m + 1 + 1 + 1) → X)) y z) =
        ∑ x₂, ∑ w' : Fin (2 * m + 1) → X,
        ∑ z, walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') :
          Fin (2 * m + 1 + 1 + 1) → X)) y z := fun x₁ =>
      sum_fin_cons (n := 2 * m + 1) (fun w'' => ∑ z, walkYZ μ
        (List.ofFn (Fin.cons x₁ w'' : Fin (2 * m + 1 + 1 + 1) → X)) y z)
    rw [Finset.sum_congr rfl (fun x₁ _ => h2 x₁)]
    simp_rw [key]
    have e : ∀ x₁ x₂ : X, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' *
        (if 0 < margY μ y' then (1 : ℝ) else 0) =
        ∑ z', stepYZ μ x₁ y z' *
          ∑ y', stepZY μ x₂ z' y' * (if 0 < margY μ y' then (1 : ℝ) else 0) := by
      intro x₁ x₂
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc]
    simp_rw [e]
    have e2 : ∀ x₁ : X, ∑ x₂, ∑ z', stepYZ μ x₁ y z' * ∑ y', stepZY μ x₂ z' y' *
        (if 0 < margY μ y' then (1 : ℝ) else 0) =
        ∑ z', stepYZ μ x₁ y z' * (if 0 < margZ μ z' then (1 : ℝ) else 0) := by
      intro x₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [← Finset.mul_sum, ← sum_stepZY_mul μ (fun y' => if 0 < margY μ y' then (1 : ℝ) else 0)
        (fun y' h => if_pos h) z']
    simp_rw [e2]
    exact sum_stepYZ_mul μ (fun z' => if 0 < margZ μ z' then (1 : ℝ) else 0)
      (fun z' h => if_pos h) y

lemma walkYZ_replicate_pos (μ : FinProb (X × Y × Z)) (x : X) (m : ℕ) :
    ∀ (y : Y) (z : Z), μ.prob (x, y, z) ≠ 0 → 0 < walkYZ μ (List.replicate (2 * m + 1) x) y z := by
  induction m with
  | zero =>
    intro y z h
    simpa [walkYZ] using stepYZ_pos μ h
  | succ m ih =>
    intro y z h
    have e : List.replicate (2 * (m + 1) + 1) x = x :: x :: List.replicate (2 * m + 1) x := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring]
      rfl
    rw [e, walkYZ, Matrix.mul_apply]
    have hnn : ∀ y', 0 ≤ (stepYZ μ x * stepZY μ x) y y' *
        walkYZ μ (List.replicate (2 * m + 1) x) y' z := fun y' => by
      refine mul_nonneg ?_ (walkYZ_nonneg μ _ _ _)
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y' _ => hnn y') (Finset.mem_univ y))
    refine mul_pos ?_ (ih y z h)
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (stepYZ_pos μ h) (stepZY_pos μ h))
      (Finset.single_le_sum (f := fun z' => stepYZ μ x y z' * stepZY μ x z' y)
        (fun z' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
        (Finset.mem_univ z))

/-- normalisation of `pathWeight` (the bundled `FinProb` is then `pathTrick μ ℓ hℓ`) -/
theorem sum_pathWeight (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∑ q : (Fin ℓ → X) × Y × Z, pathWeight μ ℓ hℓ q.1 q.2.1 q.2.2 = 1 := by
  obtain ⟨m, rfl⟩ := hℓ
  simp_rw [Fintype.sum_prod_type, pathWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_walkYZ_row]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (sum_margY μ)
  by_cases h : 0 < margY μ y
  · simp [h]
  · have : margY μ y = 0 := le_antisymm (not_lt.mp h) (margY_nonneg μ y)
    simp [this]

/-- paper IV `lem:reverse-embed`, step `constant-word-in-support` -/
theorem const_word_mem_pathWeight_pos (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    {x : X} {y : Y} {z : Z} (h : μ.prob (x, y, z) ≠ 0) :
    0 < pathWeight μ ℓ hℓ (fun _ => x) y z := by
  have hy : 0 < margY μ y :=
    lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)) (prob_le_margY μ x y z)
  unfold pathWeight
  refine mul_pos hy ?_
  rw [List.ofFn_const]
  obtain ⟨m, rfl⟩ := hℓ
  exact walkYZ_replicate_pos μ x m y z h

/-- paper IV `lemma-path-definitions-agree`, step `walk-reversal-and-concatenation` (concatenation, `Γ → Γ`) -/
theorem walkYY_append (μ : FinProb (X × Y × Z)) (xs ys : List X) (hxs : Even xs.length)
    (hys : Even ys.length) :
    walkYY μ (xs ++ ys) = walkYY μ xs * walkYY μ ys := by
  obtain ⟨n, hn⟩ := hxs
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [walkYY]
  | succ n ih =>
    match xs, hn with
    | x₁ :: x₂ :: rest, hn =>
      have h := ih rest (by simp at hn; omega)
      rw [List.cons_append, List.cons_append]
      simp only [walkYY]
      rw [h]
      simp only [Matrix.mul_assoc]
    | [_], hn => exact absurd hn (by simp <;> omega)

/-- paper IV `lemma-path-definitions-agree`, step `walk-reversal-and-concatenation` (concatenation, `Γ → Φ`) -/
theorem walkYZ_append (μ : FinProb (X × Y × Z)) (xs ys : List X) (hxs : Even xs.length)
    (hys : Odd ys.length) : walkYZ μ (xs ++ ys) = walkYY μ xs * walkYZ μ ys := by
  obtain ⟨n, hn⟩ := hxs
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [walkYY]
  | succ n ih =>
    match xs, hn with
    | x₁ :: x₂ :: rest, hn =>
      have h := ih rest (by simp at hn; omega)
      rw [List.cons_append, List.cons_append]
      simp only [walkYY, walkYZ]
      rw [h]
      simp only [Matrix.mul_assoc]
    | [_], hn => exact absurd hn (by simp <;> omega)

lemma detailed_balance_step (μ : FinProb (X × Y × Z)) (x₁ x₂ : X) (y y' : Y) :
    margY μ y * (stepYZ μ x₁ * stepZY μ x₂) y y' =
      margY μ y' * (stepYZ μ x₂ * stepZY μ x₁) y' y := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, ← mul_assoc, margY_mul_stepYZ, margY_mul_stepYZ]
  simp only [stepZY, Matrix.of_apply]
  ring

/-- paper IV `lemma-path-definitions-agree`, step `walk-reversal-and-concatenation` (reversal) -/
theorem walkYY_reverse (μ : FinProb (X × Y × Z)) (xs : List X) (hxs : Even xs.length)
    (y y' : Y) :
    margY μ y * walkYY μ xs y y' = margY μ y' * walkYY μ xs.reverse y' y := by
  obtain ⟨n, hn⟩ := hxs
  induction n generalizing xs y y' with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    by_cases h : y = y'
    · subst h; simp [walkYY]
    · simp [walkYY, Matrix.one_apply, h, Ne.symm h]
  | succ n ih =>
    match xs, hn with
    | [_], hn => exact absurd hn (by simp <;> omega)
    | x₁ :: x₂ :: rest, hn =>
      have hlen : rest.length = n + n := by simp at hn; omega
      have hrev : (x₁ :: x₂ :: rest).reverse = rest.reverse ++ [x₂, x₁] := by simp
      have hM : walkYY μ [x₂, x₁] = stepYZ μ x₂ * stepZY μ x₁ := by simp [walkYY]
      rw [hrev, walkYY_append μ _ _ ⟨n, by simp [hlen]⟩ ⟨1, rfl⟩, hM]
      simp only [walkYY]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      calc ∑ y'', margY μ y * ((stepYZ μ x₁ * stepZY μ x₂) y y'' * walkYY μ rest y'' y')
          = ∑ y'', (stepYZ μ x₂ * stepZY μ x₁) y'' y * (margY μ y'' * walkYY μ rest y'' y') := by
            refine Finset.sum_congr rfl fun y'' _ => ?_
            rw [← mul_assoc, detailed_balance_step]; ring
        _ = ∑ y'', margY μ y' * (walkYY μ rest.reverse y' y'' *
              (stepYZ μ x₂ * stepZY μ x₁) y'' y) := by
            refine Finset.sum_congr rfl fun y'' _ => ?_
            rw [ih rest y'' y' hlen]; ring

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.Frozen.FinProbSupport -/
/-
# Frozen definition: the support of a distribution

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]

/-- The support `{a : π(a) ≠ 0}`. -/
def support (π : FinProb α) : Set α := {a | π.prob a ≠ 0}

end FinProb

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.FinProbMarginalPi -/
/-
# Frozen definition: marginals of a product of alphabets

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]

/-- The marginal of a distribution on a product `∏ᵢ Aᵢ` of alphabets on its `j`-th factor. -/
def marginalPi {k : ℕ} {A : Fin k → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : FinProb (∀ i, A i)) (j : Fin k) : FinProb (A j) where
  prob a := ∑ t with t j = a, μ.prob t
  nonneg _ := sum_nonneg fun t _ => μ.nonneg t
  sum_eq_one := by
    rw [← μ.sum_eq_one, ← sum_fiberwise univ (fun t => t j) μ.prob]

end FinProb

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.NoNontrivialAbelianEmbeddingPi -/
/-
# Frozen definition: no nontrivial abelian embedding (Definition 1.3)

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

/-- Definition 1.3 for a product `∏ᵢ Aᵢ` of possibly different alphabets: every abelian
embedding of `S` into every abelian group is trivial, i.e. if maps `σᵢ : Aᵢ → G` satisfy
`∑ᵢ σᵢ(aᵢ) = 0` for every `a ∈ S`, then every `σᵢ` is constant. -/
def NoNontrivialAbelianEmbeddingPi {k : ℕ} {A : Fin k → Type*} (S : Set (∀ i, A i)) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (σ : ∀ i, A i → G), (∀ a ∈ S, ∑ i, σ i (a i) = 0) →
    ∀ i (x y : A i), σ i x = σ i y

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.TrackB.Embedding -/
/-
# Track B: the shared abelian-embedding file

One `Fin k`-indexed definition of abelian embedding and of pairwise connectedness, consumed by both
Track B regions, plus the ternary `X × Y × Z` view of the paper IV region (`Tri.ofProd`), the bridge to the
frozen `NoNontrivialAbelianEmbeddingPi`, and the leaf lemmas on embeddings.

Statements covered: paper IV `definition-abelian-embedding`, `definition-linear-reduction`,
`claim-affine-shift-zero-in-image`, `lem:bound-p-in-embed`; the paper's
`d-abelianEmbedding#full-marginal-support`; `definition-pairwise-connected` of paper IV, CSP_7 and
CSP_6; CSP_7 `obs:sub`, `obs:pc`.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials
namespace TrackB

universe u

/- ### k-ary primitives (same indexing as the frozen `NoNontrivialAbelianEmbeddingPi`) -/
section Pi
variable {k : ℕ} {A : Fin k → Type*}

/-- `σ` is an abelian embedding of `S`: `∑ᵢ σᵢ(aᵢ) = 0` on `S`. -/
def IsEmbeddingPi (S : Set (∀ i, A i)) {G : Type*} [AddCommGroup G] (σ : ∀ i, A i → G) : Prop :=
  ∀ a ∈ S, ∑ i, σ i (a i) = 0

/-- non-trivial: some component is not constant. -/
def IsNontrivialPi {G : Type*} (σ : ∀ i, A i → G) : Prop := ∃ i x y, σ i x ≠ σ i y

/-- `S` admits a non-trivial abelian embedding into the group `G`. -/
def AdmitsEmbeddingIntoPi (S : Set (∀ i, A i)) (G : Type*) [AddCommGroup G] : Prop :=
  ∃ σ : ∀ i, A i → G, IsEmbeddingPi S σ ∧ IsNontrivialPi σ

/-- `S` admits a non-trivial abelian embedding into some abelian group (universe `Type`, as frozen). -/
def AdmitsAbelianEmbeddingPi (S : Set (∀ i, A i)) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G), AdmitsEmbeddingIntoPi S G

/-- bridge to the frozen definition. -/
theorem noNontrivialAbelianEmbeddingPi_iff (S : Set (∀ i, A i)) :
    NoNontrivialAbelianEmbeddingPi S ↔ ¬ AdmitsAbelianEmbeddingPi S := by
  constructor
  · rintro h ⟨G, _, σ, hσ, i, x, y, hxy⟩
    exact hxy (h G σ hσ i x y)
  · intro h G _ σ hσ i x y
    by_contra hxy
    exact h ⟨G, inferInstance, σ, hσ, i, x, y, hxy⟩

/-- the bipartite graph `(A i ⊔ A j, supp μ_{ij})` of `S`. -/
def pairGraph (S : Set (∀ i, A i)) (i j : Fin k) : SimpleGraph (A i ⊕ A j) :=
  SimpleGraph.fromRel fun u v => ∃ a b, u = Sum.inl a ∧ v = Sum.inr b ∧ ∃ t ∈ S, t i = a ∧ t j = b

/-- pairwise connected (whole alphabets as vertices, as in the source). -/
def PairwiseConnectedSet (S : Set (∀ i, A i)) : Prop :=
  ∀ i j, i ≠ j → (pairGraph S i j).Connected

/-- a distribution is pairwise connected iff its support is. -/
def PairwiseConnectedDist [∀ i, Fintype (A i)] (μ : FinProb (∀ i, A i)) : Prop :=
  PairwiseConnectedSet μ.support
end Pi

/- ### ternary view `X × Y × Z` as the `k = 3` case (derived, not a second definition) -/
section Tri
variable {X Y Z : Type u}

def Tri (X Y Z : Type u) : Fin 3 → Type u
  | 0 => X
  | 1 => Y
  | 2 => Z

def Tri.ofProd (p : X × Y × Z) : ∀ i, Tri X Y Z i
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

def Tri.maps {H : Type*} (σ : X → H) (γ : Y → H) (φ : Z → H) : ∀ i, Tri X Y Z i → H
  | 0 => σ
  | 1 => γ
  | 2 => φ

def IsEmbedding3 (S : Set (X × Y × Z)) {H : Type*} [AddCommGroup H]
    (σ : X → H) (γ : Y → H) (φ : Z → H) : Prop :=
  IsEmbeddingPi (Tri.ofProd '' S) (Tri.maps σ γ φ)

def IsNontrivialEmbedding3 {H : Type*} (σ : X → H) (γ : Y → H) (φ : Z → H) : Prop :=
  IsNontrivialPi (Tri.maps σ γ φ)

def AdmitsEmbeddingInto3 (S : Set (X × Y × Z)) (H : Type*) [AddCommGroup H] : Prop :=
  AdmitsEmbeddingIntoPi (Tri.ofProd '' S) H

def AdmitsAbelianEmbedding3 (S : Set (X × Y × Z)) : Prop :=
  AdmitsAbelianEmbeddingPi (Tri.ofProd '' S)

def PairwiseConnected3 (S : Set (X × Y × Z)) : Prop :=
  PairwiseConnectedSet (Tri.ofProd '' S)

theorem isEmbedding3_iff (S : Set (X × Y × Z)) {H : Type*} [AddCommGroup H]
    (σ : X → H) (γ : Y → H) (φ : Z → H) :
    IsEmbedding3 S σ γ φ ↔ ∀ p ∈ S, σ p.1 + γ p.2.1 + φ p.2.2 = 0 := by
  unfold IsEmbedding3 IsEmbeddingPi
  simp only [Set.forall_mem_image, Fin.sum_univ_three]
  rfl

theorem isNontrivialEmbedding3_iff {H : Type*} (σ : X → H) (γ : Y → H) (φ : Z → H) :
    IsNontrivialEmbedding3 σ γ φ ↔
      ¬ ((∀ a b, σ a = σ b) ∧ (∀ a b, γ a = γ b) ∧ (∀ a b, φ a = φ b)) := by
  unfold IsNontrivialEmbedding3 IsNontrivialPi
  constructor
  · rintro ⟨i, x, y, hxy⟩ ⟨h0, h1, h2⟩
    fin_cases i
    · exact hxy (h0 x y)
    · exact hxy (h1 x y)
    · exact hxy (h2 x y)
  · intro h
    by_contra h'
    apply h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · by_contra hab; exact h' ⟨0, a, b, hab⟩
    · by_contra hab; exact h' ⟨1, a, b, hab⟩
    · by_contra hab; exact h' ⟨2, a, b, hab⟩

theorem admitsEmbeddingInto3_iff (S : Set (X × Y × Z)) (H : Type*) [AddCommGroup H] :
    AdmitsEmbeddingInto3 S H ↔ ∃ (σ : X → H) (γ : Y → H) (φ : Z → H),
      IsEmbedding3 S σ γ φ ∧ IsNontrivialEmbedding3 σ γ φ := by
  unfold AdmitsEmbeddingInto3 AdmitsEmbeddingIntoPi
  constructor
  · rintro ⟨τ, hτ, hn⟩
    have e : τ = Tri.maps (τ 0) (τ 1) (τ 2) := by
      funext i; fin_cases i <;> rfl
    refine ⟨τ 0, τ 1, τ 2, ?_, ?_⟩
    · exact (congrArg (IsEmbeddingPi (Tri.ofProd '' S)) e).mp hτ
    · exact (congrArg IsNontrivialPi e).mp hn
  · rintro ⟨σ, γ, φ, h1, h2⟩
    exact ⟨_, h1, h2⟩

theorem pairGraph_connected_swap {k : ℕ} {A : Fin k → Type*} (S : Set (∀ i, A i)) (i j : Fin k) :
    (pairGraph S i j).Connected → (pairGraph S j i).Connected := by
  intro h
  have iso : pairGraph S i j ≃g pairGraph S j i :=
    { toEquiv := Equiv.sumComm _ _
      map_rel_iff' := by
        intro u v
        simp only [pairGraph, SimpleGraph.fromRel_adj, Equiv.sumComm_apply]
        rcases u with u | u <;> rcases v with v | v <;> simp <;> aesop }
  exact iso.connected_iff.mp h

theorem pairwiseConnected3_iff (S : Set (X × Y × Z)) :
    PairwiseConnected3 S ↔
      (SimpleGraph.fromRel fun (a : X ⊕ Y) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y).Connected ∧
      (SimpleGraph.fromRel fun (a : X ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z).Connected ∧
      (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z).Connected := by
  have e01 : pairGraph (Tri.ofProd '' S) (0 : Fin 3) 1 =
      (SimpleGraph.fromRel fun (a : X ⊕ Y) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y) := by
    unfold pairGraph
    congr 1
    funext u v
    apply propext
    constructor
    · rintro ⟨a, b, rfl, rfl, t, ⟨⟨x, y, z⟩, hp, rfl⟩, h1, h2⟩
      exact ⟨x, y, z, hp, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · rintro ⟨x, y, z, hp, rfl, rfl⟩
      exact ⟨x, y, rfl, rfl, Tri.ofProd (x, y, z), ⟨_, hp, rfl⟩, rfl, rfl⟩
  have e02 : pairGraph (Tri.ofProd '' S) (0 : Fin 3) 2 =
      (SimpleGraph.fromRel fun (a : X ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z) := by
    unfold pairGraph
    congr 1
    funext u v
    apply propext
    constructor
    · rintro ⟨a, b, rfl, rfl, t, ⟨⟨x, y, z⟩, hp, rfl⟩, h1, h2⟩
      exact ⟨x, y, z, hp, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · rintro ⟨x, y, z, hp, rfl, rfl⟩
      exact ⟨x, z, rfl, rfl, Tri.ofProd (x, y, z), ⟨_, hp, rfl⟩, rfl, rfl⟩
  have e12 : pairGraph (Tri.ofProd '' S) (1 : Fin 3) 2 =
      (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z) := by
    unfold pairGraph
    congr 1
    funext u v
    apply propext
    constructor
    · rintro ⟨a, b, rfl, rfl, t, ⟨⟨x, y, z⟩, hp, rfl⟩, h1, h2⟩
      exact ⟨x, y, z, hp, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · rintro ⟨x, y, z, hp, rfl, rfl⟩
      exact ⟨y, z, rfl, rfl, Tri.ofProd (x, y, z), ⟨_, hp, rfl⟩, rfl, rfl⟩
  unfold PairwiseConnected3 PairwiseConnectedSet
  rw [← e01, ← e02, ← e12]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | exact pairGraph_connected_swap _ _ _ ‹_›

theorem noNontrivialAbelianEmbeddingPi_iff_3 (S : Set (X × Y × Z)) :
    NoNontrivialAbelianEmbeddingPi (Tri.ofProd '' S) ↔ ¬ AdmitsAbelianEmbedding3 S :=
  noNontrivialAbelianEmbeddingPi_iff _
end Tri

/- ### Linear-algebra core of `lem:bound-p-in-embed` -/
section BoundP

/-- Clearing denominators: if every integer solution of the system `rows` kills `c`, then some
non-zero integer multiple of `c` is an integer combination of the rows. -/
theorem exists_int_combination {ι N : Type*} [Fintype ι] [Fintype N]
    (rows : ι → N → ℤ) (c : N → ℤ)
    (h : ∀ v : N → ℤ, (∀ i, ∑ j, rows i j * v j = 0) → ∑ j, c j * v j = 0) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ n : ι → ℤ, ∀ j, D * c j = ∑ i, n i * rows i j := by
  classical
  let dl : (N → ℚ) → ((N → ℚ) →ₗ[ℚ] ℚ) :=
    fun w => ∑ j, w j • (LinearMap.proj j : (N → ℚ) →ₗ[ℚ] ℚ)
  have hdl : ∀ w v, dl w v = ∑ j, w j * v j := by intro w v; simp [dl]
  have hspan : dl (fun j => (c j : ℚ)) ∈
      Submodule.span ℚ (Set.range fun i => dl (fun j => (rows i j : ℚ))) := by
    apply mem_span_of_iInf_ker_le_ker
    intro v hv
    have hv' : ∀ i, ∑ j, (rows i j : ℚ) * v j = 0 := by
      intro i
      have := (Submodule.mem_iInf _).mp hv i
      rw [LinearMap.mem_ker, hdl] at this
      exact this
    rw [LinearMap.mem_ker, hdl]
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose w hw using hb
    have hw' : ∀ j, (w j : ℚ) = (b : ℤ) * v j := by
      intro j
      have := hw j
      simpa [zsmul_eq_mul] using this
    have hsys : ∀ i, ∑ j, rows i j * w j = 0 := by
      intro i
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp_rw [hw']
      have : ∑ j, (rows i j : ℚ) * ((b : ℤ) * v j) = (b : ℤ) * ∑ j, (rows i j : ℚ) * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hv' i, mul_zero]
    have hcw := h w hsys
    have : ∑ j, (c j : ℚ) * (w j : ℚ) = 0 := by exact_mod_cast hcw
    simp_rw [hw'] at this
    have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast nonZeroDivisors.coe_ne_zero b
    have h2 : (b : ℚ) * ∑ j, (c j : ℚ) * v j = 0 := by
      rw [Finset.mul_sum]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.mp h2).resolve_left hb0
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hspan
  have hcoef : ∀ j, (c j : ℚ) = ∑ i, q i * (rows i j : ℚ) := by
    intro j
    have := congrArg (fun f => f (Pi.single j 1)) hq
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hdl, smul_eq_mul] at this
    simpa [Pi.single_apply] using this.symm
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose n hn using hb
  have hn' : ∀ i, (n i : ℚ) = (b : ℤ) * q i := by
    intro i
    have := hn i
    simpa [zsmul_eq_mul] using this
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, n, fun j => ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp_rw [hn']
  rw [hcoef j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- reduction of the identity of `exists_int_combination` modulo any commutative ring. -/
theorem int_combination_apply {ι N R : Type*} [Fintype ι] [Fintype N] [CommRing R]
    (rows : ι → N → ℤ) (c : N → ℤ) (D : ℤ) (n : ι → ℤ)
    (hid : ∀ j, D * c j = ∑ i, n i * rows i j) (v : N → R)
    (hv : ∀ i, ∑ j, (rows i j : R) * v j = 0) :
    (D : R) * ∑ j, (c j : R) * v j = 0 := by
  calc (D : R) * ∑ j, (c j : R) * v j
      = ∑ j, ((D * c j : ℤ) : R) * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    _ = ∑ j, ∑ i, (n i : R) * ((rows i j : R) * v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hid j]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (n i : R) * ∑ j, (rows i j : R) * v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ = 0 := by simp [hv]

/-- indicator vector of a coordinate. -/
def indVec {N : Type*} [DecidableEq N] (n₀ : N) : N → ℤ := fun n => if n = n₀ then 1 else 0

theorem sum_indVec_mul {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R] (n₀ : N)
    (v : N → R) : ∑ j, ((indVec n₀ j : ℤ) : R) * v j = v n₀ := by
  simp [indVec]

/-- the equation vector of a support point `(x, y, z)` on the coordinates `X ⊕ Y ⊕ Z`. -/
def rowVec {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (s : X × Y × Z) :
    X ⊕ Y ⊕ Z → ℤ :=
  fun n => indVec (Sum.inl s.1 : X ⊕ Y ⊕ Z) n + indVec (Sum.inr (Sum.inl s.2.1) : X ⊕ Y ⊕ Z) n +
    indVec (Sum.inr (Sum.inr s.2.2) : X ⊕ Y ⊕ Z) n

theorem sum_rowVec_mul {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [CommRing R] (s : X × Y × Z) (v : X ⊕ Y ⊕ Z → R) :
    ∑ j, ((rowVec s j : ℤ) : R) * v j =
      v (Sum.inl s.1) + v (Sum.inr (Sum.inl s.2.1)) + v (Sum.inr (Sum.inr s.2.2)) := by
  simp only [rowVec, Int.cast_add, add_mul, Finset.sum_add_distrib, sum_indVec_mul]

/-- two coordinates of the same factor. -/
def SameKind {X Y Z : Type*} : (X ⊕ Y ⊕ Z) → (X ⊕ Y ⊕ Z) → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => True
  | _, _ => False

/-- all components of an embedding vector are constant on each factor. -/
theorem sameKind_eq_of_const {X Y Z H : Type*} (σ : X → H) (γ : Y → H) (φ : Z → H)
    (h : (∀ a b, σ a = σ b) ∧ (∀ a b, γ a = γ b) ∧ (∀ a b, φ a = φ b))
    (n n' : X ⊕ Y ⊕ Z) (hk : SameKind n n') :
    Sum.elim σ (Sum.elim γ φ) n = Sum.elim σ (Sum.elim γ φ) n' := by
  rcases n with a | b | c <;> rcases n' with a' | b' | c' <;> simp only [SameKind] at hk <;>
    first | exact absurd hk not_false | simp [h.1 a a'] | skip
  · simp [h.2.1 b b']
  · simp [h.2.2 c c']

/-- Per-instance bound: a support `S ⊆ X × Y × Z` with no non-trivial embedding into `ℤ` has none
into `ℤ/p` for all large primes `p`. -/
theorem exists_prime_bound_embedding (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set (X × Y × Z)) (hS : ¬ AdmitsEmbeddingInto3 S ℤ) :
    ∃ r : ℕ, ∀ p : ℕ, p.Prime → r < p → ¬ AdmitsEmbeddingInto3 S (ZMod p) := by
  classical
  let N := X ⊕ Y ⊕ Z
  let rows : S → N → ℤ := fun s => rowVec s.1
  have key : ∀ q : N × N, ∃ D : ℤ, D ≠ 0 ∧ (SameKind q.1 q.2 → ∃ nn : S → ℤ,
      ∀ j, D * (indVec q.1 j - indVec q.2 j) = ∑ i, nn i * rows i j) := by
    intro q
    by_cases hk : SameKind q.1 q.2
    · have hint : ∀ v : N → ℤ, (∀ i, ∑ j, rows i j * v j = 0) →
          ∑ j, (indVec q.1 j - indVec q.2 j) * v j = 0 := by
        intro v hv
        have hv' : IsEmbedding3 S (fun x => v (Sum.inl x)) (fun y => v (Sum.inr (Sum.inl y)))
            (fun z => v (Sum.inr (Sum.inr z))) := by
          rw [isEmbedding3_iff]
          intro s hs
          have := hv ⟨s, hs⟩
          have h2 := sum_rowVec_mul (R := ℤ) s v
          simp only [Int.cast_id] at h2
          simp only [rows] at this
          rw [h2] at this
          exact this
        have hc : (∀ a b, v (Sum.inl a) = v (Sum.inl b)) ∧
            (∀ a b, v (Sum.inr (Sum.inl a)) = v (Sum.inr (Sum.inl b))) ∧
            (∀ a b, v (Sum.inr (Sum.inr a)) = v (Sum.inr (Sum.inr b))) := by
          by_contra hnc
          exact hS ((admitsEmbeddingInto3_iff S ℤ).mpr
            ⟨_, _, _, hv', (isNontrivialEmbedding3_iff _ _ _).mpr hnc⟩)
        have hv_eq : v = Sum.elim (fun a => v (Sum.inl a))
            (Sum.elim (fun a => v (Sum.inr (Sum.inl a))) fun a => v (Sum.inr (Sum.inr a))) := by
          funext n; rcases n with _ | _ | _ <;> rfl
        have := (congrFun hv_eq q.1).trans
          ((sameKind_eq_of_const _ _ _ hc q.1 q.2 hk).trans (congrFun hv_eq q.2).symm)
        simp only [sub_mul, Finset.sum_sub_distrib]
        have e1 := sum_indVec_mul (R := ℤ) q.1 v
        have e2 := sum_indVec_mul (R := ℤ) q.2 v
        simp only [Int.cast_id] at e1 e2
        rw [e1, e2, sub_eq_zero]
        exact this
      obtain ⟨D, hD, nn, hnn⟩ := exists_int_combination rows _ hint
      exact ⟨D, hD, fun _ => ⟨nn, hnn⟩⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hk⟩
  choose D hD nn hnn using key
  refine ⟨Finset.univ.sup fun q => (D q).natAbs, fun p hp hpr hadm => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, γ, φ, hemb, hnt⟩ := (admitsEmbeddingInto3_iff S (ZMod p)).mp hadm
  rw [isEmbedding3_iff] at hemb
  rw [isNontrivialEmbedding3_iff] at hnt
  apply hnt
  let v : N → ZMod p := Sum.elim σ (Sum.elim γ φ)
  have hv : ∀ i : S, ∑ j, ((rows i j : ℤ) : ZMod p) * v j = 0 := by
    intro i
    simp only [rows]
    rw [sum_rowVec_mul]
    exact hemb i.1 i.2
  have step : ∀ n n' : N, SameKind n n' → v n = v n' := by
    intro n n' hk
    have hDne : ((D (n, n') : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 : (D (n, n')).natAbs ≤ Finset.univ.sup fun q => (D q).natAbs :=
        Finset.le_sup (f := fun q => (D q).natAbs) (Finset.mem_univ (n, n'))
      have h3 : (D (n, n')).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hD _)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h3) (Int.natCast_dvd.mp h0)
      omega
    have := int_combination_apply rows (fun j => indVec n j - indVec n' j) (D (n, n')) (nn (n, n') hk)
      (hnn (n, n') hk) v hv
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_indVec_mul] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hDne)
  refine ⟨fun a b => step (Sum.inl a) (Sum.inl b) trivial,
    fun a b => step (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) trivial,
    fun a b => step (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) trivial⟩

end BoundP

/- ### Paper IV definition-level and lemma statements -/

/-- Paper IV `definition-linear-reduction` (redundant clause "G ≤ H" dropped). -/
def IsLinearReduction {X Y Z : Type*} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (σ : X → G) (γ : Y → G) (φ : Z → G) (σ' : X → H) (γ' : Y → H) (φ' : Z → H) : Prop :=
  ∃ m₁ m₂ m₃ : G →+ H, Function.Injective m₁ ∧ Function.Injective m₂ ∧ Function.Injective m₃ ∧
    (∀ x, σ' x = m₁ (σ x)) ∧ (∀ y, γ' y = m₂ (γ y)) ∧ (∀ z, φ' z = m₃ (φ z))

/-- Paper IV `claim-affine-shift-zero-in-image`. -/
theorem exists_shift_zero_in_image {X Y Z : Type u} {S : Set (X × Y × Z)} (hS : S.Nonempty)
    {H : Type*} [AddCommGroup H] {σ : X → H} {γ : Y → H} {φ : Z → H}
    (h : IsEmbedding3 S σ γ φ) :
    ∃ a b c : H, a + b + c = 0 ∧
      IsEmbedding3 S (fun x => σ x - a) (fun y => γ y - b) (fun z => φ z - c) ∧
      (∃ x, σ x - a = 0) ∧ (∃ y, γ y - b = 0) ∧ (∃ z, φ z - c = 0) ∧
      (IsNontrivialEmbedding3 (fun x => σ x - a) (fun y => γ y - b) (fun z => φ z - c) ↔
        IsNontrivialEmbedding3 σ γ φ) := by
  obtain ⟨⟨x₀, y₀, z₀⟩, hp⟩ := hS
  rw [isEmbedding3_iff] at h
  have h0 := h _ hp
  refine ⟨σ x₀, γ y₀, φ z₀, h0, ?_, ⟨x₀, sub_self _⟩, ⟨y₀, sub_self _⟩, ⟨z₀, sub_self _⟩, ?_⟩
  · rw [isEmbedding3_iff]
    intro p hp'
    have := h p hp'
    have e : (σ p.1 - σ x₀) + (γ p.2.1 - γ y₀) + (φ p.2.2 - φ z₀) =
        (σ p.1 + γ p.2.1 + φ p.2.2) - (σ x₀ + γ y₀ + φ z₀) := by abel
    show (σ p.1 - σ x₀) + (γ p.2.1 - γ y₀) + (φ p.2.2 - φ z₀) = 0
    rw [e, this, h0, sub_zero]
  · rw [isNontrivialEmbedding3_iff, isNontrivialEmbedding3_iff]
    simp only [sub_left_inj]


/-- Admitting a non-trivial embedding is invariant under relabelling the alphabets (one direction). -/
theorem admitsEmbeddingInto3_map {X Y Z X' Y' Z' : Type u} (eX : X ≃ X') (eY : Y ≃ Y')
    (eZ : Z ≃ Z') (S : Set (X × Y × Z)) (H : Type*) [AddCommGroup H]
    (h : AdmitsEmbeddingInto3 S H) :
    AdmitsEmbeddingInto3 ((fun p : X × Y × Z => (eX p.1, eY p.2.1, eZ p.2.2)) '' S) H := by
  rw [admitsEmbeddingInto3_iff] at h ⊢
  obtain ⟨σ, γ, φ, he, hn⟩ := h
  refine ⟨fun x => σ (eX.symm x), fun y => γ (eY.symm y), fun z => φ (eZ.symm z), ?_, ?_⟩
  · rw [isEmbedding3_iff] at he ⊢
    rintro _ ⟨p, hp, rfl⟩
    simpa using he p hp
  · rw [isNontrivialEmbedding3_iff] at hn ⊢
    rintro ⟨h1, h2, h3⟩
    apply hn
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · simpa using h1 (eX a) (eX b)
    · simpa using h2 (eY a) (eY b)
    · simpa using h3 (eZ a) (eZ b)

theorem admitsEmbeddingInto3_map_iff {X Y Z X' Y' Z' : Type u} (eX : X ≃ X') (eY : Y ≃ Y')
    (eZ : Z ≃ Z') (S : Set (X × Y × Z)) (H : Type*) [AddCommGroup H] :
    AdmitsEmbeddingInto3 ((fun p : X × Y × Z => (eX p.1, eY p.2.1, eZ p.2.2)) '' S) H ↔
      AdmitsEmbeddingInto3 S H := by
  refine ⟨fun h => ?_, admitsEmbeddingInto3_map eX eY eZ S H⟩
  have := admitsEmbeddingInto3_map eX.symm eY.symm eZ.symm _ H h
  rw [Set.image_image] at this
  simpa using this

/-- Paper IV `lem:bound-p-in-embed` (Lemma 3.2); `r` depends only on `m`. -/
theorem bound_p_in_embed (m : ℕ) :
    ∃ r : ℕ, ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z],
      Fintype.card X ≤ m → Fintype.card Y ≤ m → Fintype.card Z ≤ m →
      ∀ μ : FinProb (X × Y × Z), ¬ AdmitsEmbeddingInto3 μ.support ℤ →
        ∀ p : ℕ, p.Prime → r < p → ¬ AdmitsEmbeddingInto3 μ.support (ZMod p) := by
  classical
  let ι := Σ abc : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
    Set (Fin abc.1.val × Fin abc.2.1.val × Fin abc.2.2.val)
  let Bound (q : ι) (r : ℕ) : Prop := ¬ AdmitsEmbeddingInto3 q.2 ℤ →
      ∀ p : ℕ, p.Prime → r < p → ¬ AdmitsEmbeddingInto3 q.2 (ZMod p)
  have hr : ∀ q : ι, ∃ r : ℕ, Bound q r := by
    intro q
    by_cases hq : AdmitsEmbeddingInto3 q.2 ℤ
    · exact ⟨0, fun h => absurd hq h⟩
    · obtain ⟨r, hr⟩ := exists_prime_bound_embedding _ _ _ q.2 hq
      exact ⟨r, fun _ => hr⟩
  choose r hr using hr
  have : Finite ι := inferInstance
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup r, ?_⟩
  intro X Y Z _ _ _ hX hY hZ μ hμ p hp hpr hadm
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let eZ := Fintype.equivFin Z
  let q : ι := ⟨(⟨Fintype.card X, Nat.lt_succ_of_le hX⟩, ⟨Fintype.card Y, Nat.lt_succ_of_le hY⟩,
      ⟨Fintype.card Z, Nat.lt_succ_of_le hZ⟩),
    (fun t : X × Y × Z => (eX t.1, eY t.2.1, eZ t.2.2)) '' μ.support⟩
  have hqr : r q ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ q)
  have h1 : ¬ AdmitsEmbeddingInto3 q.2 ℤ := fun h =>
    hμ ((admitsEmbeddingInto3_map_iff eX eY eZ μ.support ℤ).mp h)
  exact hr q h1 p hp (lt_of_le_of_lt hqr hpr)
    ((admitsEmbeddingInto3_map_iff eX eY eZ μ.support (ZMod p)).mpr hadm)

/-- `lem:bound-p-in-embed` in the literal order of the source: for alphabets of size at most `m`
there is `r` such that, for every `μ`, every prime `p > r` ... -/
theorem bound_p_in_embed_literal (m : ℕ) (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (hX : Fintype.card X ≤ m) (hY : Fintype.card Y ≤ m) (hZ : Fintype.card Z ≤ m) :
    ∃ r : ℕ, ∀ μ : FinProb (X × Y × Z), ¬ AdmitsEmbeddingInto3 μ.support ℤ →
      ∀ p : ℕ, p.Prime → r < p → ¬ AdmitsEmbeddingInto3 μ.support (ZMod p) := by
  obtain ⟨r, hr⟩ := bound_p_in_embed m
  exact ⟨r, fun μ => hr X Y Z hX hY hZ μ⟩

/- ### The `k`-ary statements -/
section P1
variable {k : ℕ} {A : Fin k → Type*}

/-- The paper's `d-abelianEmbedding#full-marginal-support`, part 1. -/
theorem full_marginal_support [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : FinProb (∀ i, A i)) (h : NoNontrivialAbelianEmbeddingPi μ.support) (i : Fin k) (a : A i) :
    0 < (μ.marginalPi i).prob a := by
  by_contra hneg
  have hnn := (μ.marginalPi i).nonneg a
  have h0 : (μ.marginalPi i).prob a = 0 := le_antisymm (not_lt.mp hneg) hnn
  have hz : ∀ t : ∀ j, A j, t i = a → μ.prob t = 0 := by
    intro t ht
    have : ∑ t' with t' i = a, μ.prob t' = 0 := h0
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ => μ.nonneg t')).mp this
    exact hh t (by simp [ht])
  -- another symbol of positive mass
  obtain ⟨b, hb⟩ : ∃ b, (μ.marginalPi i).prob b ≠ 0 := by
    by_contra hall
    push Not at hall
    have := (μ.marginalPi i).sum_eq_one
    simp [hall] at this
  have hba : b ≠ a := by
    rintro rfl; exact hb h0
  classical
  let σ : ∀ j, A j → ℤ :=
    Function.update (fun _ _ => (0 : ℤ)) i (fun x => if x = a then 1 else 0)
  have hemb : ∀ t ∈ μ.support, ∑ j, σ j (t j) = 0 := by
    intro t ht
    rw [Finset.sum_eq_single i]
    · simp only [σ, Function.update_self]
      have : t i ≠ a := fun hta => ht (hz t hta)
      simp [this]
    · intro j _ hj
      simp [σ, Function.update_of_ne hj]
    · simp
  have := h ℤ σ hemb i a b
  simp [σ, hba] at this

/-- same node, `μ_i(a) ≥ γ` (listed in the node's SOURCE_CONCLUSION). -/
theorem marginal_atom_ge [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : FinProb (∀ i, A i)) (h : NoNontrivialAbelianEmbeddingPi μ.support) {γ : ℝ}
    (hatom : ∀ a ∈ μ.support, γ ≤ μ.prob a) (i : Fin k) (a : A i) :
    γ ≤ (μ.marginalPi i).prob a := by
  have hpos := full_marginal_support μ h i a
  have hpos' : 0 < ∑ t with t i = a, μ.prob t := hpos
  obtain ⟨t, ht, htp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos'.ne'
  have hts : t ∈ μ.support := htp
  calc γ ≤ μ.prob t := hatom t hts
    _ ≤ ∑ t' with t' i = a, μ.prob t' :=
        Finset.single_le_sum (f := μ.prob) (fun t' _ => μ.nonneg t') ht

/-- same node, `|A_i| ≤ 1/γ`. -/
theorem card_le_inv_of_atom_bound [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : FinProb (∀ i, A i)) (h : NoNontrivialAbelianEmbeddingPi μ.support) {γ : ℝ} (hγ : 0 < γ)
    (hatom : ∀ a ∈ μ.support, γ ≤ μ.prob a) (i : Fin k) :
    (Fintype.card (A i) : ℝ) ≤ 1 / γ := by
  rw [le_div_iff₀ hγ]
  have h1 : ∑ _a : A i, γ ≤ ∑ a : A i, (μ.marginalPi i).prob a :=
    Finset.sum_le_sum fun a _ => marginal_atom_ge μ h hatom i a
  rw [(μ.marginalPi i).sum_eq_one] at h1
  simpa [mul_comm] using h1

/-- CSP_7 `obs:sub`, set form (the support of a restriction is the image of the support). -/
theorem noNontrivialAbelianEmbeddingPi_image_succAbove {k : ℕ} {A : Fin (k + 1) → Type*}
    (j : Fin (k + 1)) (S : Set (∀ i, A i)) (h : NoNontrivialAbelianEmbeddingPi S) :
    NoNontrivialAbelianEmbeddingPi
      ((fun (t : ∀ i, A i) (i : Fin k) => t (j.succAbove i)) '' S) := by
  intro G _ σ hσ l x y
  let σ' : ∀ i, A i → G := Fin.insertNth j (fun _ => 0) σ
  have hemb : ∀ t ∈ S, ∑ i, σ' i (t i) = 0 := by
    intro t ht
    rw [Fin.sum_univ_succAbove _ j]
    simp only [σ', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
    exact hσ _ ⟨t, ht, rfl⟩
  have := h G σ' hemb (j.succAbove l) x y
  simpa [σ'] using this

/-- CSP_7 `obs:pc` (and CSP_6 `definition-pairwise-connected` via `k = 3`). -/
theorem pairwiseConnected_of_noNontrivialAbelianEmbeddingPi [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (μ : FinProb (∀ i, A i))
    (h : NoNontrivialAbelianEmbeddingPi μ.support) : PairwiseConnectedDist μ := by
  classical
  intro i j hij
  obtain ⟨t₀, ht₀⟩ : ∃ t, t ∈ μ.support := by
    by_contra hall
    push Not at hall
    have h0 : ∀ t, μ.prob t = 0 := fun t => by
      have := hall t
      simpa [FinProb.support] using this
    have := μ.sum_eq_one
    simp [h0] at this
  have hadj : ∀ t ∈ μ.support,
      (pairGraph μ.support i j).Adj (Sum.inl (t i)) (Sum.inr (t j)) := by
    intro t ht
    simp only [pairGraph, SimpleGraph.fromRel_adj]
    exact ⟨by simp, Or.inl ⟨_, _, rfl, rfl, t, ht, rfl, rfl⟩⟩
  have : Nonempty (A i ⊕ A j) := ⟨Sum.inl (t₀ i)⟩
  refine ⟨?_⟩
  by_contra hpc
  unfold SimpleGraph.Preconnected at hpc
  push Not at hpc
  obtain ⟨u, v, huv⟩ := hpc
  let C : A i ⊕ A j → Prop := fun w => (pairGraph μ.support i j).Reachable u w
  have hC : ∀ t ∈ μ.support, (C (Sum.inl (t i)) ↔ C (Sum.inr (t j))) := fun t ht =>
    ⟨fun h => h.trans (hadj t ht).reachable, fun h => h.trans (hadj t ht).reachable.symm⟩
  let σ : ∀ l, A l → ℤ :=
    Function.update
      (Function.update (fun _ _ => (0 : ℤ)) i (fun x => if C (Sum.inl x) then 1 else 0))
      j (fun y => if C (Sum.inr y) then -1 else 0)
  have hemb : ∀ t ∈ μ.support, ∑ l, σ l (t l) = 0 := by
    intro t ht
    rw [Finset.sum_eq_add i j hij]
    · simp only [σ, Function.update_of_ne hij, Function.update_self]
      by_cases hc : C (Sum.inl (t i))
      · have := (hC t ht).mp hc
        simp [hc, this]
      · have : ¬ C (Sum.inr (t j)) := fun h' => hc ((hC t ht).mpr h')
        simp [hc, this]
    · intro l _ hl
      simp [σ, Function.update_of_ne hl.2, Function.update_of_ne hl.1]
    · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have hall := h ℤ σ hemb
  have hi : ∀ x y, (if C (Sum.inl x) then (1 : ℤ) else 0) = if C (Sum.inl y) then 1 else 0 := by
    intro x y
    have := hall i x y
    simpa [σ, Function.update_of_ne hij] using this
  have hj : ∀ x y, (if C (Sum.inr x) then (-1 : ℤ) else 0) = if C (Sum.inr y) then -1 else 0 := by
    intro x y
    exact hall j x y |> fun this => by simpa [σ] using this
  by_cases hc : C (Sum.inl (t₀ i))
  · have hc' := (hC t₀ ht₀).mp hc
    have hv : C v := by
      rcases v with x | y
      · by_contra hx
        have := hi x (t₀ i)
        simp [hx, hc] at this
      · by_contra hy
        have := hj y (t₀ j)
        simp [hy, hc'] at this
    exact huv hv
  · have hc' : ¬ C (Sum.inr (t₀ j)) := fun h' => hc ((hC t₀ ht₀).mpr h')
    have hu : C u := SimpleGraph.Reachable.refl u
    rcases u with x | y
    · have := hi x (t₀ i)
      simp [hu, hc] at this
    · have := hj y (t₀ j)
      simp [hu, hc'] at this
end P1

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.MasterEmbedding -/
/-
# Track B: master embeddings, saturation, embedding functions, Lemma 3.3

Paper IV items: `definition-master-embedding` (Definition 3.5, L1691-1696),
`def:master` (`sharp`, L1941-1946), `definition-equivalent-embeddings` (L2257-2271),
`definition-saturated` (L2004-2009), `definition-embedding-functions` (with step
`span-equals-fibre-constant`, L2368-2389), `lem:bound-k-in-embed` (Lemma 3.3, L1550-1568).

Readings: `bound_k_in_embed` carries the normalisation `ZeroInImage3` and `p.Prime`;
`IsMasterEmbedding` quantifies over normalised embeddings; `[Finite H]` is assumed for the
`embedSpan` lemmas.
-/

section

open Finset

noncomputable section
namespace RestrictedPolynomials
namespace TrackB

universe u

section Master
variable {X Y Z : Type u}

/-- normalisation convention of paper IV l. 1729-1733: `0` lies in the image of each component. -/
def ZeroInImage3 {H : Type*} [Zero H] (σ : X → H) (γ : Y → H) (φ : Z → H) : Prop :=
  (∃ x, σ x = 0) ∧ (∃ y, γ y = 0) ∧ (∃ z, φ z = 0)

/-- paper IV `definition-master-embedding` (Definition 3.5). -/
def IsMasterEmbedding (S : Set (X × Y × Z)) {s : ℕ} (H : Fin s → Type)
    [∀ i, AddCommGroup (H i)] (σ : X → ∀ i, H i) (γ : Y → ∀ i, H i) (φ : Z → ∀ i, H i) : Prop :=
  IsEmbedding3 S σ γ φ ∧
    ∀ (G : Type) [AddCommGroup G] (σ' : X → G) (γ' : Y → G) (φ' : Z → G),
      IsEmbedding3 S σ' γ' φ' → ZeroInImage3 σ' γ' φ' →
      ∃ i : Fin s, IsLinearReduction (fun x => σ x i) (fun y => γ y i) (fun z => φ z i) σ' γ' φ'

/-- paper IV `def:master`: `σ^{♯ℓ}(x₁,…,x_ℓ) = ∑_{j=1}^{ℓ} (-1)^{j+1} σ(x_j)`, with `j` shifted to `0`-indexing. -/
def sharp {X : Type*} {H : Type*} [AddCommGroup H] (σ : X → H) (ℓ : ℕ) (x : Fin ℓ → X) : H :=
  ∑ j : Fin ℓ, ((-1 : ℤ) ^ j.val) • σ (x j)

/-- paper IV `definition-equivalent-embeddings`. -/
def EquivalentEmbeddings {H H' : Type*} (σ : X → H) (γ : Y → H) (φ : Z → H)
    (σ' : X → H') (γ' : Y → H') (φ' : Z → H') : Prop :=
  (∃ m : Set.range σ ≃ Set.range σ', ∀ x, (m ⟨σ x, x, rfl⟩ : H') = σ' x) ∧
  (∃ m : Set.range γ ≃ Set.range γ', ∀ y, (m ⟨γ y, y, rfl⟩ : H') = γ' y) ∧
  (∃ m : Set.range φ ≃ Set.range φ', ∀ z, (m ⟨φ z, z, rfl⟩ : H') = φ' z)

/-- paper IV `definition-saturated`: the image is a subgroup. -/
def IsSaturated {H : Type*} [AddCommGroup H] {W : Type*} (σ : W → H) : Prop :=
  ∃ K : AddSubgroup H, (K : Set H) = Set.range σ

/-- a triple is saturated when each component is. -/
def IsSaturated3 {H : Type*} [AddCommGroup H] (σ : X → H) (γ : Y → H) (φ : Z → H) : Prop :=
  IsSaturated σ ∧ IsSaturated γ ∧ IsSaturated φ

/-- paper IV `definition-embedding-functions`: `Embed_σ = Span{χ ∘ σ : χ ∈ Ĥ}`. -/
def embedSpan {W : Type*} {H : Type*} [AddCommGroup H] (σ : W → H) : Submodule ℂ (W → ℂ) :=
  Submodule.span ℂ (Set.range fun χ : AddChar H ℂ => fun w => χ (σ w))

/-- paper IV `definition-embedding-functions`, step `span-equals-fibre-constant`. -/
theorem embedSpan_eq_fibreConstant {W : Type*} {H : Type*} [AddCommGroup H] [Finite H]
    (σ : W → H) (f : W → ℂ) :
    f ∈ embedSpan σ ↔ ∃ F : H → ℂ, f = F ∘ σ := by
  have hmap : embedSpan σ = Submodule.map (LinearMap.funLeft ℂ ℂ σ)
      (Submodule.span ℂ (Set.range fun χ : AddChar H ℂ => (χ : H → ℂ))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have htop : Submodule.span ℂ (Set.range fun χ : AddChar H ℂ => (χ : H → ℂ)) = ⊤ := by
    have := (AddChar.complexBasis H).span_eq
    rw [AddChar.coe_complexBasis] at this
    exact this
  rw [hmap, htop, Submodule.map_top, LinearMap.mem_range]
  constructor
  · rintro ⟨F, hF⟩; exact ⟨F, hF.symm⟩
  · rintro ⟨F, hF⟩; exact ⟨F, hF.symm⟩

theorem embedSpan_iff_fibre_constant {W : Type*} {H : Type*} [AddCommGroup H] [Finite H]
    (σ : W → H) (f : W → ℂ) :
    f ∈ embedSpan σ ↔ ∀ w w', σ w = σ w' → f w = f w' := by
  rw [embedSpan_eq_fibreConstant]
  constructor
  · rintro ⟨F, rfl⟩ w w' h
    simp [h]
  · intro h
    classical
    refine ⟨fun a => if ha : ∃ w, σ w = a then f ha.choose else 0, ?_⟩
    funext w
    have ha : ∃ w', σ w' = σ w := ⟨w, rfl⟩
    simp only [Function.comp_apply, ha, dite_true]
    exact (h _ _ ha.choose_spec).symm

/- ### Linear-algebra input for Lemma 3.3 -/

open scoped Classical in
/-- Clearing denominators for the three-factor system: every pair of coordinates of the same factor
is, up to a non-zero integer, a combination of the equations; the multipliers are bounded. -/
theorem bk_exists_coeff_bound (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set (X × Y × Z)) (hS : ¬ AdmitsEmbeddingInto3 S ℤ) :
    ∃ C : ℕ, ∀ n n' : X ⊕ Y ⊕ Z, SameKind n n' → ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ C ∧
      ∃ nn : S → ℤ, ∀ j, D * (indVec n j - indVec n' j) = ∑ i, nn i * rowVec i.1 j := by
  let N := X ⊕ Y ⊕ Z
  let rows : S → N → ℤ := fun s => rowVec s.1
  have key : ∀ q : N × N, ∃ D : ℤ, D ≠ 0 ∧ (SameKind q.1 q.2 → ∃ nn : S → ℤ,
      ∀ j, D * (indVec q.1 j - indVec q.2 j) = ∑ i, nn i * rows i j) := by
    intro q
    by_cases hk : SameKind q.1 q.2
    · have hint : ∀ v : N → ℤ, (∀ i, ∑ j, rows i j * v j = 0) →
          ∑ j, (indVec q.1 j - indVec q.2 j) * v j = 0 := by
        intro v hv
        have hv' : IsEmbedding3 S (fun x => v (Sum.inl x)) (fun y => v (Sum.inr (Sum.inl y)))
            (fun z => v (Sum.inr (Sum.inr z))) := by
          rw [isEmbedding3_iff]
          intro s hs
          have := hv ⟨s, hs⟩
          have h2 := sum_rowVec_mul (R := ℤ) s v
          simp only [Int.cast_id] at h2
          simp only [rows] at this
          rw [h2] at this
          exact this
        have hc : (∀ a b, v (Sum.inl a) = v (Sum.inl b)) ∧
            (∀ a b, v (Sum.inr (Sum.inl a)) = v (Sum.inr (Sum.inl b))) ∧
            (∀ a b, v (Sum.inr (Sum.inr a)) = v (Sum.inr (Sum.inr b))) := by
          by_contra hnc
          exact hS ((admitsEmbeddingInto3_iff S ℤ).mpr
            ⟨_, _, _, hv', (isNontrivialEmbedding3_iff _ _ _).mpr hnc⟩)
        have hv_eq : v = Sum.elim (fun a => v (Sum.inl a))
            (Sum.elim (fun a => v (Sum.inr (Sum.inl a))) fun a => v (Sum.inr (Sum.inr a))) := by
          funext n; rcases n with _ | _ | _ <;> rfl
        have := (congrFun hv_eq q.1).trans
          ((sameKind_eq_of_const _ _ _ hc q.1 q.2 hk).trans (congrFun hv_eq q.2).symm)
        simp only [sub_mul, Finset.sum_sub_distrib]
        have e1 := sum_indVec_mul (R := ℤ) q.1 v
        have e2 := sum_indVec_mul (R := ℤ) q.2 v
        simp only [Int.cast_id] at e1 e2
        rw [e1, e2, sub_eq_zero]
        exact this
      obtain ⟨D, hD, nn, hnn⟩ := exists_int_combination rows _ hint
      exact ⟨D, hD, fun _ => ⟨nn, hnn⟩⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hk⟩
  choose D hD nn hnn using key
  refine ⟨Finset.univ.sup fun q => (D q).natAbs, fun n n' hk => ⟨D (n, n'), hD _, ?_,
    nn (n, n') hk, hnn (n, n') hk⟩⟩
  exact Finset.le_sup (f := fun q => (D q).natAbs) (Finset.mem_univ (n, n'))

/-- divisibility: `p^k ∣ D b` with `D ≠ 0` forces `p^(k-e) ∣ b` for the `p`-part `p^e` of `D`. -/
theorem bk_dvd_of_dvd_mul {p : ℕ} (hp : p.Prime) (k : ℕ) (D b : ℤ) (hD : D ≠ 0)
    (h : ((p ^ k : ℕ) : ℤ) ∣ D * b) :
    ∃ e : ℕ, p ^ e ∣ D.natAbs ∧ ((p ^ (k - e) : ℕ) : ℤ) ∣ b := by
  have h1 : p ^ k ∣ D.natAbs * b.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using this
  obtain ⟨e, D', hD', hDe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hD) p
    hp.one_lt.ne'
  refine ⟨e, ⟨D', hDe⟩, ?_⟩
  rw [Int.natCast_dvd]
  rcases le_or_gt k e with hke | hke
  · simp [Nat.sub_eq_zero_of_le hke]
  · have hk' : p ^ k = p ^ e * p ^ (k - e) := by rw [← pow_add]; congr 1; omega
    rw [hDe, mul_assoc, hk'] at h1
    have h2 : p ^ (k - e) ∣ D' * b.natAbs := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h1
    have hcop : Nat.Coprime (p ^ (k - e)) D' :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hD')
    exact hcop.dvd_of_dvd_mul_left h2

/-- the conclusion of Lemma 3.3 for one fixed support, with one constant `C` for `p₀` and `k₀`. -/
def BkGood {X Y Z : Type} (S : Set (X × Y × Z)) (C : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime →
    ∀ (σ : X → ZMod (p ^ k)) (γ : Y → ZMod (p ^ k)) (φ : Z → ZMod (p ^ k)),
      IsEmbedding3 S σ γ φ → IsNontrivialEmbedding3 σ γ φ → ZeroInImage3 σ γ φ →
      p ≤ C ∧ ∃ k' : ℕ, k' ≤ C ∧
        ∃ (σ' : X → ZMod (p ^ k')) (γ' : Y → ZMod (p ^ k')) (φ' : Z → ZMod (p ^ k')),
          IsEmbedding3 S σ' γ' φ' ∧ IsLinearReduction σ' γ' φ' σ γ φ

theorem BkGood.mono {X Y Z : Type} {S : Set (X × Y × Z)} {C C' : ℕ} (h : BkGood S C)
    (hC : C ≤ C') : BkGood S C' := by
  intro p k hp σ γ φ h1 h2 h3
  obtain ⟨h4, k', hk', r⟩ := h p k hp σ γ φ h1 h2 h3
  exact ⟨h4.trans hC, k', hk'.trans hC, r⟩

/-- Per-instance form of Lemma 3.3. -/
theorem bk_good (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set (X × Y × Z)) (hS : ¬ AdmitsEmbeddingInto3 S ℤ) : ∃ C : ℕ, BkGood S C := by
  classical
  obtain ⟨C, hC⟩ := bk_exists_coeff_bound X Y Z S hS
  refine ⟨C, fun p k hp σ γ φ hemb hnt hz => ?_⟩
  let v : X ⊕ Y ⊕ Z → ZMod (p ^ k) := Sum.elim σ (Sum.elim γ φ)
  have hemb' := (isEmbedding3_iff S σ γ φ).mp hemb
  have hv : ∀ i : S, ∑ j, ((rowVec i.1 j : ℤ) : ZMod (p ^ k)) * v j = 0 := by
    intro i
    rw [sum_rowVec_mul]
    exact hemb' i.1 i.2
  obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩, ⟨z0, hz0⟩⟩ := hz
  let zp : X ⊕ Y ⊕ Z → X ⊕ Y ⊕ Z :=
    Sum.elim (fun _ => Sum.inl x0) (Sum.elim (fun _ => Sum.inr (Sum.inl y0))
      fun _ => Sum.inr (Sum.inr z0))
  have hzp : ∀ n, SameKind n (zp n) := by
    intro n; rcases n with _ | _ | _ <;> exact trivial
  have hvzp : ∀ n, v (zp n) = 0 := by
    intro n; rcases n with _ | _ | _
    · exact hx0
    · exact hy0
    · exact hz0
  have hkey : ∀ n, ∃ e : ℕ, ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ C ∧ p ^ e ∣ D.natAbs ∧
      ∃ b : ℤ, v n = (b : ZMod (p ^ k)) ∧ ((p ^ (k - e) : ℕ) : ℤ) ∣ b := by
    intro n
    obtain ⟨D, hD0, hDC, nn, hnn⟩ := hC n (zp n) (hzp n)
    have h1 := int_combination_apply (R := ZMod (p ^ k)) (fun i : S => rowVec i.1)
      (fun j => indVec n j - indVec (zp n) j) D nn hnn v hv
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_indVec_mul, hvzp,
      sub_zero] at h1
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (v n)
    have h2 : (((D * b : ℤ)) : ZMod (p ^ k)) = 0 := by
      rw [Int.cast_mul, hb]; exact h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    obtain ⟨e, he1, he2⟩ := bk_dvd_of_dvd_mul hp k D b hD0 h2
    exact ⟨e, D, hD0, hDC, he1, b, hb.symm, he2⟩
  -- Step 1: `p ≤ C`
  have hpC : p ≤ C := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ n, v n = 0 := by
      intro n
      obtain ⟨e, D, hD0, hDC, he1, b, hb, he2⟩ := hkey n
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he
        rw [hb]
        simp only [Nat.sub_zero] at he2
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd b _).mpr he2
      · exfalso
        have h3 : p ∣ D.natAbs := (dvd_pow_self p he.ne').trans he1
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) h3
        omega
    exact absurd ((isNontrivialEmbedding3_iff σ γ φ).mp hnt)
      (not_not.mpr ⟨fun a b => (hall (Sum.inl a)).trans (hall (Sum.inl b)).symm,
        fun a b => (hall (Sum.inr (Sum.inl a))).trans (hall (Sum.inr (Sum.inl b))).symm,
        fun a b => (hall (Sum.inr (Sum.inr a))).trans (hall (Sum.inr (Sum.inr b))).symm⟩)
  refine ⟨hpC, ?_⟩
  -- Step 2: `k'`
  by_cases hkC : k ≤ C
  · refine ⟨k, hkC, σ, γ, φ, hemb, ?_⟩
    exact ⟨AddMonoidHom.id _, AddMonoidHom.id _, AddMonoidHom.id _, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  push Not at hkC
  have hdiv : ∀ n, ∃ a : ℤ, v n = (a : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) := by
    intro n
    obtain ⟨e, D, hD0, hDC, he1, b, hb, he2⟩ := hkey n
    have he3 : p ^ e ≤ C := (Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) he1).trans hDC
    have he4 : e < C := (Nat.lt_pow_self hp.one_lt).trans_le he3
    have h5 : ((p ^ (k - C) : ℕ) : ℤ) ∣ b :=
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans he2
    obtain ⟨a, ha⟩ := h5
    refine ⟨a, ?_⟩
    rw [hb, ha]; push_cast; ring
  choose aσ haσ using fun x => hdiv (Sum.inl x)
  choose aγ haγ using fun y => hdiv (Sum.inr (Sum.inl y))
  choose aφ haφ using fun z => hdiv (Sum.inr (Sum.inr z))
  let f : ℤ →+ ZMod (p ^ k) :=
    (AddMonoidHom.mulRight ((p : ZMod (p ^ k)) ^ (k - C))).comp (Int.castAddHom _)
  have hf : f ((p ^ C : ℕ) : ℤ) = 0 := by
    show (((p ^ C : ℕ) : ℤ) : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) = 0
    have : (p : ZMod (p ^ k)) ^ C * (p : ZMod (p ^ k)) ^ (k - C) = ((p ^ k : ℕ) : ZMod (p ^ k)) := by
      rw [← pow_add]; push_cast; congr 1; omega
    push_cast
    rw [this, ZMod.natCast_self]
  let m : ZMod (p ^ C) →+ ZMod (p ^ k) := ZMod.lift (p ^ C) ⟨f, hf⟩
  have hm : ∀ a : ℤ, m (a : ZMod (p ^ C)) = (a : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) :=
    fun a => ZMod.lift_coe _ _ _
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective t
    rw [hm] at ht
    have h1 : (((b * (p ^ (k - C) : ℕ) : ℤ)) : ZMod (p ^ k)) = 0 := by
      push_cast; exact ht
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hk' : ((p ^ k : ℕ) : ℤ) = ((p ^ C : ℕ) : ℤ) * ((p ^ (k - C) : ℕ) : ℤ) := by
      push_cast; rw [← pow_add]; congr 1; omega
    rw [hk'] at h1
    have hne : ((p ^ (k - C) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero (k - C) hp.ne_zero
    exact (mul_dvd_mul_iff_right hne).mp h1
  refine ⟨C, le_rfl, fun x => (aσ x : ZMod (p ^ C)), fun y => (aγ y : ZMod (p ^ C)),
    fun z => (aφ z : ZMod (p ^ C)), ?_, m, m, m, hinj, hinj, hinj, ?_, ?_, ?_⟩
  · rw [isEmbedding3_iff]
    intro s hs
    apply hinj
    rw [map_add, map_add, hm, hm, hm, map_zero]
    have := hemb' s hs
    have e1 : σ s.1 = (aσ s.1 : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) := haσ s.1
    have e2 : γ s.2.1 = (aγ s.2.1 : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) := haγ s.2.1
    have e3 : φ s.2.2 = (aφ s.2.2 : ZMod (p ^ k)) * ((p : ZMod (p ^ k)) ^ (k - C)) := haφ s.2.2
    rw [e1, e2, e3] at this
    exact this
  · intro x; rw [hm]; exact haσ x
  · intro y; rw [hm]; exact haγ y
  · intro z; rw [hm]; exact haφ z

theorem BkGood.of_image {X Y Z X' Y' Z' : Type} (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    {S : Set (X × Y × Z)} {C : ℕ}
    (h : BkGood ((fun p : X × Y × Z => (eX p.1, eY p.2.1, eZ p.2.2)) '' S) C) :
    BkGood S C := by
  intro p k hp σ γ φ h1 h2 h3
  have h1' : IsEmbedding3 ((fun p : X × Y × Z => (eX p.1, eY p.2.1, eZ p.2.2)) '' S)
      (fun x => σ (eX.symm x)) (fun y => γ (eY.symm y)) (fun z => φ (eZ.symm z)) := by
    rw [isEmbedding3_iff]
    rintro _ ⟨q, hq, rfl⟩
    simpa using (isEmbedding3_iff S σ γ φ).mp h1 q hq
  have h2' : IsNontrivialEmbedding3 (fun x => σ (eX.symm x)) (fun y => γ (eY.symm y))
      (fun z => φ (eZ.symm z)) := by
    rw [isNontrivialEmbedding3_iff] at h2 ⊢
    rintro ⟨a1, a2, a3⟩
    apply h2
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · simpa using a1 (eX a) (eX b)
    · simpa using a2 (eY a) (eY b)
    · simpa using a3 (eZ a) (eZ b)
  have h3' : ZeroInImage3 (fun x => σ (eX.symm x)) (fun y => γ (eY.symm y))
      (fun z => φ (eZ.symm z)) := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := h3
    exact ⟨⟨eX x, by simpa using hx⟩, ⟨eY y, by simpa using hy⟩, ⟨eZ z, by simpa using hz⟩⟩
  obtain ⟨hpC, k', hk', σ', γ', φ', he, m1, m2, m3, i1, i2, i3, r1, r2, r3⟩ :=
    h p k hp _ _ _ h1' h2' h3'
  refine ⟨hpC, k', hk', fun x => σ' (eX x), fun y => γ' (eY y), fun z => φ' (eZ z), ?_,
    m1, m2, m3, i1, i2, i3, ?_, ?_, ?_⟩
  · rw [isEmbedding3_iff]
    intro q hq
    simpa using (isEmbedding3_iff _ _ _ _).mp he _ ⟨q, hq, rfl⟩
  · intro x; simpa using r1 (eX x)
  · intro y; simpa using r2 (eY y)
  · intro z; simpa using r3 (eZ z)

/-- paper IV `lem:bound-k-in-embed` (Lemma 3.3), with the normalisation of l. 1731-1733
(`ZeroInImage3`), `p₀, k₀` before the alphabets as in `bound_p_in_embed`. -/
theorem bound_k_in_embed (m : ℕ) :
    ∃ p₀ k₀ : ℕ, ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z],
      Fintype.card X ≤ m → Fintype.card Y ≤ m → Fintype.card Z ≤ m →
      ∀ μ : FinProb (X × Y × Z), ¬ AdmitsEmbeddingInto3 μ.support ℤ →
      ∀ p k : ℕ, p.Prime →
      ∀ (σ : X → ZMod (p ^ k)) (γ : Y → ZMod (p ^ k)) (φ : Z → ZMod (p ^ k)),
        IsEmbedding3 μ.support σ γ φ → IsNontrivialEmbedding3 σ γ φ → ZeroInImage3 σ γ φ →
        p ≤ p₀ ∧ ∃ k' : ℕ, k' ≤ k₀ ∧
          ∃ (σ' : X → ZMod (p ^ k')) (γ' : Y → ZMod (p ^ k')) (φ' : Z → ZMod (p ^ k')),
            IsEmbedding3 μ.support σ' γ' φ' ∧ IsLinearReduction σ' γ' φ' σ γ φ := by
  classical
  let ι := Σ abc : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
    Set (Fin abc.1.val × Fin abc.2.1.val × Fin abc.2.2.val)
  have hr : ∀ q : ι, ∃ C : ℕ, ¬ AdmitsEmbeddingInto3 q.2 ℤ → BkGood q.2 C := by
    intro q
    by_cases hq : AdmitsEmbeddingInto3 q.2 ℤ
    · exact ⟨0, fun h => absurd hq h⟩
    · obtain ⟨C, hC⟩ := bk_good _ _ _ q.2 hq
      exact ⟨C, fun _ => hC⟩
  choose C hC using hr
  have : Finite ι := inferInstance
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup C, Finset.univ.sup C, ?_⟩
  intro X Y Z _ _ _ hX hY hZ μ hμ p k hp σ γ φ h1 h2 h3
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let eZ := Fintype.equivFin Z
  let q : ι := ⟨(⟨Fintype.card X, Nat.lt_succ_of_le hX⟩, ⟨Fintype.card Y, Nat.lt_succ_of_le hY⟩,
      ⟨Fintype.card Z, Nat.lt_succ_of_le hZ⟩),
    (fun t : X × Y × Z => (eX t.1, eY t.2.1, eZ t.2.2)) '' μ.support⟩
  have hqr : C q ≤ Finset.univ.sup C := Finset.le_sup (Finset.mem_univ q)
  have h0 : ¬ AdmitsEmbeddingInto3 q.2 ℤ := fun h =>
    hμ ((admitsEmbeddingInto3_map_iff eX eY eZ μ.support ℤ).mp h)
  have hg : BkGood μ.support (Finset.univ.sup C) :=
    BkGood.of_image eX eY eZ ((hC q h0).mono hqr)
  exact hg p k hp σ γ φ h1 h2 h3

theorem bound_k_in_embed_literal (m : ℕ) (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (hX : Fintype.card X ≤ m) (hY : Fintype.card Y ≤ m) (hZ : Fintype.card Z ≤ m) :
    ∃ p₀ k₀ : ℕ, ∀ μ : FinProb (X × Y × Z), ¬ AdmitsEmbeddingInto3 μ.support ℤ →
      ∀ p k : ℕ, p.Prime →
      ∀ (σ : X → ZMod (p ^ k)) (γ : Y → ZMod (p ^ k)) (φ : Z → ZMod (p ^ k)),
        IsEmbedding3 μ.support σ γ φ → IsNontrivialEmbedding3 σ γ φ → ZeroInImage3 σ γ φ →
        p ≤ p₀ ∧ ∃ k' : ℕ, k' ≤ k₀ ∧
          ∃ (σ' : X → ZMod (p ^ k')) (γ' : Y → ZMod (p ^ k')) (φ' : Z → ZMod (p ^ k')),
            IsEmbedding3 μ.support σ' γ' φ' ∧ IsLinearReduction σ' γ' φ' σ γ φ := by
  obtain ⟨p₀, k₀, h⟩ := bound_k_in_embed m
  exact ⟨p₀, k₀, fun μ => h X Y Z hX hY hZ μ⟩

end Master
end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.PathTrickEmbedding -/
/-
# Track B: the path trick and embeddings (paper IV, Section 3.2)

Source: paper IV (`writeup_stability.tex`), L1740-1754 (definition), L1887-1932
(Lemma 3.10), L1960-1974 (Lemma 3.12, trivial-`H` form only), L1982-2001 (Lemma 3.13).

The general-`H` form of Lemma 3.12 is deliberately NOT stated.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section PathTrickEmb
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem pathWeight_nonneg (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) (w : Fin ℓ → X)
    (y : Y) (z : Z) : 0 ≤ pathWeight μ ℓ hℓ w y z :=
  mul_nonneg (margY_nonneg μ y) (walkYZ_nonneg μ _ y z)

/-- `Σ'`: the words of `Σ^ℓ` that occur as the label vector of a support point of `μ_ℓ`. -/
abbrev PathX (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) : Type :=
  {w : Fin ℓ → X // ∃ (y : Y) (z : Z), pathWeight μ ℓ hℓ w y z ≠ 0}

instance (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) : Fintype (PathX μ ℓ hℓ) :=
  Fintype.ofFinite _

theorem sum_pathWeight_subtype (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∑ p : PathX μ ℓ hℓ × Y × Z, pathWeight μ ℓ hℓ p.1.1 p.2.1 p.2.2 = 1 := by
  classical
  rw [← sum_pathWeight μ hℓ]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : Fin ℓ → X => ∃ (y : Y) (z : Z),
      pathWeight μ ℓ hℓ w y z ≠ 0) (p := fun w : Fin ℓ → X => ∃ (y : Y) (z : Z),
      pathWeight μ ℓ hℓ w y z ≠ 0) (fun w => by simp)
      (fun w => ∑ y, ∑ z, pathWeight μ ℓ hℓ w y z)]
  rw [Finset.sum_filter_of_ne]
  intro w _ hw
  by_contra hne
  apply hw
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
  by_contra h
  exact hne ⟨y, z, h⟩

/-- The path-trick distribution `μ_ℓ` of paper IV §3.2 on `Σ' × Γ × Φ` (walk definition, `ℓ` odd). -/
def pathTrick (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) :
    FinProb (PathX μ ℓ hℓ × Y × Z) where
  prob p := pathWeight μ ℓ hℓ p.1.1 p.2.1 p.2.2
  nonneg _ := pathWeight_nonneg μ hℓ _ _ _
  sum_eq_one := sum_pathWeight_subtype μ hℓ

theorem pathTrick_prob (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) (w : PathX μ ℓ hℓ)
    (y : Y) (z : Z) : (pathTrick μ ℓ hℓ).prob (w, y, z) = pathWeight μ ℓ hℓ w.1 y z := rfl

/- ### Private helpers -/

private def altL {X H : Type*} [AddCommGroup H] (σ : X → H) : List X → H
  | [] => 0
  | x :: xs => σ x - altL σ xs

private lemma sharp_eq_altL {X H : Type*} [AddCommGroup H] (σ : X → H) :
    ∀ (ℓ : ℕ) (w : Fin ℓ → X), sharp σ ℓ w = altL σ (List.ofFn w)
  | 0, w => by simp [sharp, altL]
  | n + 1, w => by
    rw [List.ofFn_succ, altL, ← sharp_eq_altL σ n (fun i => w i.succ)]
    simp only [sharp, Fin.sum_univ_succ, pow_succ, pow_zero, Fin.val_zero, Fin.val_succ]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, mul_comm, mul_smul]

private lemma altL_walk (μ : FinProb (X × Y × Z)) {H : Type*} [AddCommGroup H]
    {σ : X → H} {γ : Y → H} {φ : Z → H}
    (h : ∀ x y z, μ.prob (x, y, z) ≠ 0 → σ x + γ y + φ z = 0) :
    ∀ (n : ℕ) (xs : List X), xs.length = 2 * n + 1 → ∀ (y : Y) (z : Z),
      walkYZ μ xs y z ≠ 0 → altL σ xs = -γ y - φ z := by
  intro n
  induction n with
  | zero =>
    intro xs hlen y z hw
    match xs, hlen with
    | [x], _ =>
      have hp : μ.prob (x, y, z) ≠ 0 := by
        intro h0
        apply hw
        simp [walkYZ, stepYZ, h0]
      have := h x y z hp
      simp only [altL, sub_zero]
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
      rw [← this]; abel
  | succ n ih =>
    intro xs hlen y z hw
    match xs, hlen with
    | x₁ :: x₂ :: rest, hlen =>
      have hl : rest.length = 2 * n + 1 := by simp at hlen; omega
      rw [walkYZ, Matrix.mul_apply] at hw
      obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rcases mul_ne_zero_iff.1 hy' with ⟨h1, h2⟩
      rw [Matrix.mul_apply] at h1
      obtain ⟨z', -, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      rcases mul_ne_zero_iff.1 hz' with ⟨h3, h4⟩
      have p1 : μ.prob (x₁, y, z') ≠ 0 := by
        intro h0; apply h3; simp [stepYZ, h0]
      have p2 : μ.prob (x₂, y', z') ≠ 0 := by
        intro h0; apply h4; simp [stepZY, h0]
      have e1 := h x₁ y z' p1
      have e2 := h x₂ y' z' p2
      have e3 := ih rest hl y' z h2
      simp only [altL]
      rw [e3]
      have a1 : σ x₁ = -γ y - φ z' := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← e1]; abel
      have a2 : σ x₂ = -γ y' - φ z' := by rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← e2]; abel
      rw [a1, a2]; abel

private lemma emb_prob (μ : FinProb (X × Y × Z)) {H : Type*} [AddCommGroup H]
    {σ : X → H} {γ : Y → H} {φ : Z → H} (h : IsEmbedding3 μ.support σ γ φ) :
    ∀ x y z, μ.prob (x, y, z) ≠ 0 → σ x + γ y + φ z = 0 := fun x y z hp =>
  (isEmbedding3_iff _ _ _ _).1 h (x, y, z) hp

private lemma sharp_walk (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) {H : Type*}
    [AddCommGroup H] {σ : X → H} {γ : Y → H} {φ : Z → H}
    (h : IsEmbedding3 μ.support σ γ φ) (w : Fin ℓ → X) (y : Y) (z : Z)
    (hw : pathWeight μ ℓ hℓ w y z ≠ 0) : sharp σ ℓ w = -γ y - φ z := by
  obtain ⟨n, hn⟩ := hℓ
  have hw' : walkYZ μ (List.ofFn w) y z ≠ 0 := (mul_ne_zero_iff.1 hw).2
  rw [sharp_eq_altL]
  exact altL_walk μ (emb_prob μ h) n _ (by simp [hn]) y z hw'

/-- paper IV `lem:master-stays`, step `sharp-is-embedding`. -/
theorem sharp_isEmbedding (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) {H : Type*}
    [AddCommGroup H] {σ : X → H} {γ : Y → H} {φ : Z → H}
    (h : IsEmbedding3 μ.support σ γ φ) :
    IsEmbedding3 (pathTrick μ ℓ hℓ).support (fun w : PathX μ ℓ hℓ => sharp σ ℓ w.1) γ φ := by
  rw [isEmbedding3_iff]
  rintro ⟨w, y, z⟩ hp
  have hp' : pathWeight μ ℓ hℓ w.1 y z ≠ 0 := hp
  simp only
  rw [sharp_walk μ hℓ h w.1 y z hp']
  abel

/-- paper IV `lem:reverse-embed` (Lemma 3.10). -/
theorem reverse_embed (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) {H : Type*}
    [AddCommGroup H] (σ : PathX μ ℓ hℓ → H) (γ : Y → H) (φ : Z → H)
    (h : IsEmbedding3 (pathTrick μ ℓ hℓ).support σ γ φ) :
    ∃ σ' : X → H, IsEmbedding3 μ.support σ' γ φ ∧ ∀ w : PathX μ ℓ hℓ, σ w = sharp σ' ℓ w.1 := by
  classical
  have hmem : ∀ x y z, μ.prob (x, y, z) ≠ 0 →
      ∃ y' z', pathWeight μ ℓ hℓ (fun _ => x) y' z' ≠ 0 := fun x y z hp =>
    ⟨y, z, (const_word_mem_pathWeight_pos μ hℓ hp).ne'⟩
  let σ' : X → H := fun x =>
    if hx : ∃ y z, μ.prob (x, y, z) ≠ 0 then
      σ ⟨fun _ => x, hmem x hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec⟩
    else 0
  have hσ' : ∀ x y z, (hp : μ.prob (x, y, z) ≠ 0) →
      σ' x = σ ⟨fun _ => x, hmem x y z hp⟩ := by
    intro x y z hp
    have hx : ∃ y z, μ.prob (x, y, z) ≠ 0 := ⟨y, z, hp⟩
    simp only [σ', dif_pos hx]
  have hemb := (isEmbedding3_iff _ _ _ _).1 h
  have key : ∀ x y z, (hp : μ.prob (x, y, z) ≠ 0) → σ' x + γ y + φ z = 0 := by
    intro x y z hp
    rw [hσ' x y z hp]
    exact hemb (⟨fun _ => x, hmem x y z hp⟩, y, z)
      (by show pathWeight μ ℓ hℓ (fun _ => x) y z ≠ 0
          exact (const_word_mem_pathWeight_pos μ hℓ hp).ne')
  have hE : IsEmbedding3 μ.support σ' γ φ := by
    rw [isEmbedding3_iff]
    rintro ⟨x, y, z⟩ hp
    exact key x y z hp
  refine ⟨σ', hE, fun w => ?_⟩
  obtain ⟨y, z, hyz⟩ := w.2
  have h1 : σ w + γ y + φ z = 0 := hemb (w, y, z) hyz
  rw [sharp_walk μ hℓ hE w.1 y z hyz]
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h1]; abel

private lemma const_of_not_admits (μ : FinProb (X × Y × Z))
    (h : ¬ AdmitsAbelianEmbedding3 μ.support) {G : Type} [AddCommGroup G]
    {σ : X → G} {γ : Y → G} {φ : Z → G} (he : IsEmbedding3 μ.support σ γ φ) :
    (∀ a b, σ a = σ b) ∧ (∀ a b, γ a = γ b) ∧ (∀ a b, φ a = φ b) := by
  by_contra hc
  exact h ⟨G, inferInstance, (admitsEmbeddingInto3_iff _ _).2
    ⟨σ, γ, φ, he, (isNontrivialEmbedding3_iff _ _ _).2 hc⟩⟩

/-- trivial-H form of paper IV `lem:master-stays`: `μ_ℓ` admits no non-trivial abelian embedding when
`μ` admits none. -/
theorem not_admitsAbelianEmbedding_pathTrick (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : ¬ AdmitsAbelianEmbedding3 μ.support) :
    ¬ AdmitsAbelianEmbedding3 (pathTrick μ ℓ hℓ).support := by
  rintro ⟨G, _, hA⟩
  obtain ⟨σ, γ, φ, he, hn⟩ := (admitsEmbeddingInto3_iff _ _).1
    (show AdmitsEmbeddingInto3 (pathTrick μ ℓ hℓ).support G from hA)
  obtain ⟨σ', he', hσ⟩ := reverse_embed μ hℓ σ γ φ he
  obtain ⟨c1, c2, c3⟩ := const_of_not_admits μ h he'
  refine (isNontrivialEmbedding3_iff _ _ _).1 hn ⟨fun a b => ?_, c2, c3⟩
  rw [hσ a, hσ b]
  unfold sharp
  exact Finset.sum_congr rfl fun j _ => by rw [c1 (a.1 j) (b.1 j)]

private lemma exists_support (μ : FinProb (X × Y × Z)) : ∃ p, p ∈ μ.support := by
  by_contra hne
  push_neg at hne
  have : ∀ p, μ.prob p = 0 := fun p => by
    by_contra h0; exact hne p h0
  have h1 := μ.sum_eq_one
  simp [this] at h1

/-- CSP_7 `thm:3csp-bkm2`, step `trivial-master-embedding`. -/
theorem trivial_master_embedding (μ : FinProb (X × Y × Z))
    (h : ¬ AdmitsAbelianEmbedding3 μ.support) :
    IsMasterEmbedding μ.support (s := 1) (fun _ => Unit)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
      IsSaturated3 (fun (_ : X) (_ : Fin 1) => (0 : Unit)) (fun (_ : Y) (_ : Fin 1) => (0 : Unit))
        (fun (_ : Z) (_ : Fin 1) => (0 : Unit)) ∧
      ∀ a b c : Fin 1 → Unit, a + b + c = 0 → ∃ p ∈ μ.support,
        (fun (_ : X) (_ : Fin 1) => (0 : Unit)) p.1 = a ∧
          (fun (_ : Y) (_ : Fin 1) => (0 : Unit)) p.2.1 = b ∧
          (fun (_ : Z) (_ : Fin 1) => (0 : Unit)) p.2.2 = c := by
  obtain ⟨p0, hp0⟩ := exists_support μ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [isEmbedding3_iff]
    intro p _
    exact Subsingleton.elim _ _
  · intro G _ σ' γ' φ' he hz
    obtain ⟨c1, c2, c3⟩ := const_of_not_admits μ h he
    obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩, ⟨z0, hz0⟩⟩ := hz
    refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact Function.injective_of_subsingleton _
      | (intro x; simp only [AddMonoidHom.zero_apply]; first
          | exact (c1 x x0).trans hx0
          | exact (c2 x y0).trans hy0
          | exact (c3 x z0).trans hz0)
  · refine ⟨⟨⊤, ?_⟩, ⟨⊤, ?_⟩, ⟨⊤, ?_⟩⟩
    · ext t
      simp only [AddSubgroup.coe_top, Set.mem_univ, Set.mem_range, true_iff]
      exact ⟨p0.1, trivial⟩
    · ext t
      simp only [AddSubgroup.coe_top, Set.mem_univ, Set.mem_range, true_iff]
      exact ⟨p0.2.1, trivial⟩
    · ext t
      simp only [AddSubgroup.coe_top, Set.mem_univ, Set.mem_range, true_iff]
      exact ⟨p0.2.2, trivial⟩
  · intro a b c _
    exact ⟨p0, hp0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- trivial-H form of paper IV `lem:master-stays` (Lemma 3.12): if `μ` admits no non-trivial abelian embedding,
the zero maps into `{0}` are a master embedding of the path trick `μ_ℓ`. The general-`H` lemma is NOT
stated. -/
theorem master_stays_trivial (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : ¬ AdmitsAbelianEmbedding3 μ.support) :
    IsMasterEmbedding (pathTrick μ ℓ hℓ).support (s := 1) (fun _ => Unit)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  (trivial_master_embedding (pathTrick μ ℓ hℓ) (not_admitsAbelianEmbedding_pathTrick μ hℓ h)).1

/- ### Lemma 3.13: connectedness -/

private lemma lift_connected {X A W : Type} [Nonempty A] (R : X → A → Prop) (R' : W → A → Prop)
    (c : X → W) (hc : ∀ x a, R x a → R' (c x) a) (hW : ∀ w, ∃ a, R' w a)
    (G : SimpleGraph (X ⊕ A)) (G' : SimpleGraph (W ⊕ A))
    (hG : ∀ u v, G.Adj u v → (∃ x a, R x a ∧ u = Sum.inl x ∧ v = Sum.inr a) ∨
      (∃ x a, R x a ∧ v = Sum.inl x ∧ u = Sum.inr a))
    (hG' : ∀ w a, R' w a → G'.Adj (Sum.inl w) (Sum.inr a))
    (hconn : G.Connected) : G'.Connected := by
  let f : X ⊕ A → W ⊕ A := Sum.map c id
  have hom : ∀ u v, G.Adj u v → G'.Adj (f u) (f v) := by
    intro u v hadj
    rcases hG u v hadj with ⟨x, a, hr, rfl, rfl⟩ | ⟨x, a, hr, rfl, rfl⟩
    · exact hG' _ _ (hc x a hr)
    · exact (hG' _ _ (hc x a hr)).symm
  let F : G →g G' := ⟨f, fun {u v} h => hom u v h⟩
  have hA : ∀ a a' : A, G'.Reachable (Sum.inr a) (Sum.inr a') := fun a a' =>
    (hconn.preconnected (Sum.inr a) (Sum.inr a')).map F
  have hu : ∀ u : W ⊕ A, ∃ a, G'.Reachable u (Sum.inr a) := by
    rintro (w | a)
    · obtain ⟨a, ha⟩ := hW w
      exact ⟨a, (hG' w a ha).reachable⟩
    · exact ⟨a, SimpleGraph.Reachable.refl _⟩
  obtain ⟨a0⟩ := ‹Nonempty A›
  refine ⟨fun u v => ?_⟩
  obtain ⟨a, ha⟩ := hu u
  obtain ⟨a', ha'⟩ := hu v
  exact ha.trans ((hA a a').trans ha'.symm)

private lemma exists_const_map (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∃ c : X → PathX μ ℓ hℓ, ∀ x y z, μ.prob (x, y, z) ≠ 0 → (c x).1 = fun _ => x := by
  classical
  obtain ⟨p0, hp0⟩ := exists_support μ
  have hmem : ∀ x y z, μ.prob (x, y, z) ≠ 0 →
      ∃ y' z', pathWeight μ ℓ hℓ (fun _ => x) y' z' ≠ 0 := fun x y z hp =>
    ⟨y, z, (const_word_mem_pathWeight_pos μ hℓ hp).ne'⟩
  refine ⟨fun x => if hx : ∃ y z, μ.prob (x, y, z) ≠ 0 then
      ⟨fun _ => x, hmem x hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec⟩
    else ⟨fun _ => p0.1, hmem p0.1 p0.2.1 p0.2.2 hp0⟩, ?_⟩
  intro x y z hp
  have hx : ∃ y z, μ.prob (x, y, z) ≠ 0 := ⟨y, z, hp⟩
  simp only [dif_pos hx]

private lemma const_mem_support (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (c : X → PathX μ ℓ hℓ) (hc : ∀ x y z, μ.prob (x, y, z) ≠ 0 → (c x).1 = fun _ => x)
    {x : X} {y : Y} {z : Z} (hp : μ.prob (x, y, z) ≠ 0) :
    (c x, y, z) ∈ (pathTrick μ ℓ hℓ).support := by
  show pathWeight μ ℓ hℓ (c x).1 y z ≠ 0
  rw [hc x y z hp]
  exact (const_word_mem_pathWeight_pos μ hℓ hp).ne'

/-- paper IV `lem:path-keeps-connectedness`, step `x-graphs-connected`. -/
theorem pathTrick_xGraphs_connected (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : PairwiseConnected3 μ.support) :
    (SimpleGraph.fromRel fun (a : PathX μ ℓ hℓ ⊕ Y) b =>
        ∃ w y z, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support ∧ a = Sum.inl w ∧ b = Sum.inr y).Connected ∧
    (SimpleGraph.fromRel fun (a : PathX μ ℓ hℓ ⊕ Z) b =>
        ∃ w y z, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support ∧ a = Sum.inl w ∧ b = Sum.inr z).Connected := by
  obtain ⟨c, hc⟩ := exists_const_map μ hℓ
  obtain ⟨p0, hp0⟩ := exists_support μ
  obtain ⟨h1, h2, -⟩ := (pairwiseConnected3_iff _).1 h
  constructor
  · haveI : Nonempty Y := ⟨p0.2.1⟩
    refine lift_connected (fun x y => ∃ z, (x, y, z) ∈ μ.support)
      (fun w y => ∃ z, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support) c ?_ ?_ _ _ ?_ ?_ h1
    · rintro x y ⟨z, hz⟩
      exact ⟨z, const_mem_support μ hℓ c hc hz⟩
    · intro w
      obtain ⟨y, z, hyz⟩ := w.2
      exact ⟨y, z, hyz⟩
    · intro u v hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj with ⟨_, ⟨x, y, z, hm, rfl, rfl⟩ | ⟨x, y, z, hm, rfl, rfl⟩⟩
      · exact Or.inl ⟨x, y, ⟨z, hm⟩, rfl, rfl⟩
      · exact Or.inr ⟨x, y, ⟨z, hm⟩, rfl, rfl⟩
    · rintro w a ⟨z, hz⟩
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl ⟨w, a, z, hz, rfl, rfl⟩⟩
  · haveI : Nonempty Z := ⟨p0.2.2⟩
    refine lift_connected (fun x z => ∃ y, (x, y, z) ∈ μ.support)
      (fun w z => ∃ y, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support) c ?_ ?_ _ _ ?_ ?_ h2
    · rintro x z ⟨y, hy⟩
      exact ⟨y, const_mem_support μ hℓ c hc hy⟩
    · intro w
      obtain ⟨y, z, hyz⟩ := w.2
      exact ⟨z, y, hyz⟩
    · intro u v hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj with ⟨_, ⟨x, y, z, hm, rfl, rfl⟩ | ⟨x, y, z, hm, rfl, rfl⟩⟩
      · exact Or.inl ⟨x, z, ⟨y, hm⟩, rfl, rfl⟩
      · exact Or.inr ⟨x, z, ⟨y, hm⟩, rfl, rfl⟩
    · rintro w a ⟨y, hy⟩
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl ⟨w, y, a, hy, rfl, rfl⟩⟩

/-- paper IV `lem:path-keeps-connectedness`, step `gamma-phi-connected`. -/
theorem pathTrick_gammaPhi_connected (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : PairwiseConnected3 μ.support) :
    (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ w y z, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support ∧ a = Sum.inl y ∧ b = Sum.inr z).Connected := by
  obtain ⟨c, hc⟩ := exists_const_map μ hℓ
  obtain ⟨-, -, h3⟩ := (pairwiseConnected3_iff _).1 h
  refine SimpleGraph.Connected.mono ?_ h3
  intro u v hadj
  rw [SimpleGraph.fromRel_adj] at hadj ⊢
  rcases hadj with ⟨hne, ⟨x, y, z, hm, rfl, rfl⟩ | ⟨x, y, z, hm, rfl, rfl⟩⟩
  · exact ⟨hne, Or.inl ⟨c x, y, z, const_mem_support μ hℓ c hc hm, rfl, rfl⟩⟩
  · exact ⟨hne, Or.inr ⟨c x, y, z, const_mem_support μ hℓ c hc hm, rfl, rfl⟩⟩

/-- paper IV `lem:path-keeps-connectedness` (first assertion). -/
theorem pathTrick_pairwiseConnected (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : PairwiseConnected3 μ.support) : PairwiseConnected3 (pathTrick μ ℓ hℓ).support := by
  rw [pairwiseConnected3_iff]
  exact ⟨(pathTrick_xGraphs_connected μ hℓ h).1, (pathTrick_xGraphs_connected μ hℓ h).2,
    pathTrick_gammaPhi_connected μ hℓ h⟩

end PathTrickEmb

/- ### Completeness of the `Γ–Φ` graph -/

section Complete

/-- an odd walk of `2N+1` steps with positive weight -/
private def Qpos {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] (μ : FinProb (X × Y × Z)) (N : ℕ) (y : Y) (z : Z) : Prop :=
  ∃ xs : List X, xs.length = 2 * N + 1 ∧ 0 < walkYZ μ xs y z

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

private lemma Qpos_zero (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z}
    (h : μ.prob (x, y, z) ≠ 0) : Qpos μ 0 y z :=
  ⟨[x], rfl, by simpa [walkYZ] using stepYZ_pos μ h⟩

private lemma Qpos_prepend (μ : FinProb (X × Y × Z)) {N : ℕ} {y y' : Y} {z z' : Z} {x₁ x₂ : X}
    (hQ : Qpos μ N y' z) (h1 : μ.prob (x₁, y, z') ≠ 0) (h2 : μ.prob (x₂, y', z') ≠ 0) :
    Qpos μ (N + 1) y z := by
  obtain ⟨xs, hlen, hpos⟩ := hQ
  refine ⟨x₁ :: x₂ :: xs, by simp [hlen]; ring, ?_⟩
  rw [walkYZ, Matrix.mul_apply]
  have hnn : ∀ y'', 0 ≤ (stepYZ μ x₁ * stepZY μ x₂) y y'' * walkYZ μ xs y'' z := fun y'' => by
    refine mul_nonneg ?_ (walkYZ_nonneg μ _ _ _)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z'' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y'' _ => hnn y'') (Finset.mem_univ y'))
  refine mul_pos ?_ hpos
  rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (stepYZ_pos μ h1) (stepZY_pos μ h2))
    (Finset.single_le_sum (f := fun z'' => stepYZ μ x₁ y z'' * stepZY μ x₂ z'' y')
      (fun z'' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
      (Finset.mem_univ z'))

private lemma Qpos_mono (μ : FinProb (X × Y × Z)) {y : Y} {z : Z}
    (he : ∃ x z', μ.prob (x, y, z') ≠ 0) {N : ℕ} (hQ : Qpos μ N y z) :
    ∀ k, Qpos μ (N + k) y z := by
  obtain ⟨x, z', hx⟩ := he
  intro k
  induction k with
  | zero => simpa using hQ
  | succ k ih => exact Qpos_prepend μ ih hx hx

private lemma walk_claim (μ : FinProb (X × Y × Z)) :
    ∀ (u v : Y ⊕ Z) (p : (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ μ.support ∧ a = Sum.inl y ∧ b = Sum.inr z).Walk u v), ∀ z, v = Sum.inr z →
      (∀ y, u = Sum.inl y → ∃ N, p.length = 2 * N + 1 ∧ Qpos μ N y z) ∧
      (∀ z0, u = Sum.inr z0 → (p.length = 0 ∧ z0 = z) ∨
        ∃ N, p.length = 2 * N + 2 ∧ ∃ y1 x, μ.prob (x, y1, z0) ≠ 0 ∧ Qpos μ N y1 z) := by
  intro u v p
  induction p with
  | nil =>
    intro z hv
    refine ⟨fun y hy => ?_, fun z0 hz0 => ?_⟩
    · rw [hv] at hy; cases hy
    · rw [hv] at hz0
      exact Or.inl ⟨rfl, (Sum.inr.inj hz0).symm⟩
  | @cons u v w hadj p ih =>
    intro z hw
    have ihv := ih z hw
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x, y, z', hm, rfl, rfl⟩ | ⟨x, y, z', hm, rfl, rfl⟩⟩
    · refine ⟨fun y1 hy1 => ?_, fun z0 hz0 => by cases hz0⟩
      have hy1' : y1 = y := (Sum.inl.inj hy1).symm
      subst hy1'
      rcases ihv.2 z' rfl with ⟨hl, hz⟩ | ⟨N, hl, y2, x', hx', hQ⟩
      · refine ⟨0, by simp [hl], ?_⟩
        subst hz
        exact Qpos_zero μ hm
      · exact ⟨N + 1, by simp [hl]; ring, Qpos_prepend μ hQ hm hx'⟩
    · refine ⟨fun y1 hy1 => (by cases hy1), fun z0 hz0 => ?_⟩
      have hz0' : z0 = z' := (Sum.inr.inj hz0).symm
      subst hz0'
      obtain ⟨N, hl, hQ⟩ := ihv.1 y rfl
      exact Or.inr ⟨N, by simp [hl], y, x, hm, hQ⟩

private lemma Y_has_edge (μ : FinProb (X × Y × Z)) (z0 : Z)
    (h3 : (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ μ.support ∧ a = Sum.inl y ∧ b = Sum.inr z).Connected) (y : Y) :
    ∃ x z, μ.prob (x, y, z) ≠ 0 := by
  obtain ⟨p⟩ := h3.preconnected (Sum.inl y) (Sum.inr z0)
  cases p with
  | cons hadj _ =>
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x, y', z, hm, h1, h2⟩ | ⟨x, y', z, hm, h1, h2⟩⟩
    · cases h1; exact ⟨x, z, hm⟩
    · cases h2

end Complete

section Complete2
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- paper IV `lem:path-keeps-connectedness`, step `gamma-phi-complete`, with the uniformity of the source's
`ℓ₀(|Σ|,|Γ|,|Φ|)` closed over the alphabet bound `m` and the extension to all odd `ℓ ≥ ℓ₀`. -/
theorem pathTrick_gammaPhi_complete (m : ℕ) :
    ∃ ℓ₀ : ℕ, ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
      [DecidableEq X] [DecidableEq Y] [DecidableEq Z],
      Fintype.card X ≤ m → Fintype.card Y ≤ m → Fintype.card Z ≤ m →
      ∀ μ : FinProb (X × Y × Z), PairwiseConnected3 μ.support →
      ∀ (ℓ : ℕ) (hℓ : Odd ℓ), ℓ₀ ≤ ℓ →
      ∀ (y : Y) (z : Z), ∃ w : PathX μ ℓ hℓ, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support := by
  refine ⟨2 * m, ?_⟩
  intro X Y Z _ _ _ _ _ _ hX hY hZ μ h ℓ hℓ hle y z
  obtain ⟨p0, hp0⟩ := exists_support μ
  obtain ⟨-, -, h3⟩ := (pairwiseConnected3_iff _).1 h
  obtain ⟨p, hpath, -⟩ := h3.exists_path_of_dist (Sum.inl y) (Sum.inr z)
  have hlt := hpath.length_lt
  rw [Fintype.card_sum] at hlt
  obtain ⟨N, hN, hQ⟩ := (walk_claim μ _ _ p z rfl).1 y rfl
  obtain ⟨n, hn⟩ := id hℓ
  have hNn : N + (n - N) = n := by omega
  have hedge := Y_has_edge μ p0.2.2 h3 y
  obtain ⟨xs, hlen, hpos⟩ := hNn ▸ Qpos_mono μ hedge hQ (n - N)
  obtain ⟨x, z', hxz⟩ := hedge
  have hm : 0 < margY μ y :=
    lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg _) (Ne.symm hxz)) (prob_le_margY μ x y z')
  let w : Fin ℓ → X := fun i => xs[i.1]'(by have := i.2; omega)
  have hw : List.ofFn w = xs := by
    apply List.ext_getElem
    · simp [hlen, hn]
    · intro i h1 h2; simp [w]
  have hne : pathWeight μ ℓ hℓ w y z ≠ 0 := by
    unfold pathWeight
    rw [hw]
    exact (mul_pos hm hpos).ne'
  exact ⟨⟨w, y, z, hne⟩, hne⟩

end Complete2

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.Frozen.FinProbPi -/
/-
# Frozen definition: the product measure `π^{⊗ι}`

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]

/-- The product measure `π^{⊗ι}` on `ι → α`. -/
def pi (π : FinProb α) (ι : Type*) [Fintype ι] [DecidableEq ι] : FinProb (ι → α) where
  prob x := ∏ i, π.prob (x i)
  nonneg _ := prod_nonneg fun i _ => π.nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun _ a => π.prob a)]
    simp [π.sum_eq_one]

end FinProb

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.FinProbCExpect -/
/-
# Frozen definition: complex expectation

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]

/-- `𝔼_π f = ∑ₓ π(x) f(x)` for a complex-valued `f`. -/
def cexpect (π : FinProb α) (f : α → ℂ) : ℂ := ∑ a, (π.prob a : ℂ) * f a

end FinProb

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.TrackB.K6PathTrick -/
/-
# Track B: the CSP_6 path tricks, connectivity, `suppmu`, `mu-minus`

Source: CSP_6, l. 686-775: `def:pathtrick`,
`lemma:suppmu#apply-path-keeps-connectedness`, `lemma:suppmu`, `thm:toswap#mu-minus`.

Formalization choices: coin-selected pair for `mu-minus`; the `y`
and `z` tricks start at `Σ` and keep `f`; thresholds `2^r ≥ |start| + |end|` (sharp at equal
sizes); `PathX` word alphabets; the general form of `mu-minus` takes `hsupp` and an injective label map.
The weight `α` is not uniform here; the uniform weight is in Supplement D.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

/- ### Transport of a distribution along an equivalence of carriers -/
section K6ptPerm

/-- the law of `e a` for `a ∼ π`. -/
def k6ptPerm {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α) : FinProb β where
  prob b := π.prob (e.symm b)
  nonneg _ := π.nonneg _
  sum_eq_one := by
    rw [← π.sum_eq_one]
    exact Equiv.sum_comp e.symm π.prob

theorem k6ptPerm_prob {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α)
    (b : β) : (k6ptPerm e π).prob b = π.prob (e.symm b) := rfl

theorem k6ptPerm_support {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α) :
    (k6ptPerm e π).support = e '' π.support := by
  ext b
  simp [FinProb.support, k6ptPerm, Equiv.image_eq_preimage_symm]

theorem k6pt_cexpect_perm {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α)
    (G : β → ℂ) : (k6ptPerm e π).cexpect G = π.cexpect (fun a => G (e a)) := by
  unfold FinProb.cexpect
  rw [← Equiv.sum_comp e (fun b => (((k6ptPerm e π).prob b : ℝ) : ℂ) * G b)]
  simp [k6ptPerm]

theorem k6pt_cexpect_pi_perm {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α)
    (ι : Type) [Fintype ι] [DecidableEq ι] (G : (ι → β) → ℂ) :
    ((k6ptPerm e π).pi ι).cexpect G = (π.pi ι).cexpect (fun p => G (fun i => e (p i))) := by
  unfold FinProb.cexpect
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : ι => e)
    (fun b => ((((k6ptPerm e π).pi ι).prob b : ℝ) : ℂ) * G b)]
  simp [FinProb.pi, k6ptPerm]
  rfl

end K6ptPerm

/- ### The CSP_6 path tricks (`def:pathtrick`) -/
section K6ptDefs

/-- `(x, y, z) ↦ (y, x, z)`: read `μ` with labels `y`, start `x`, end `z`. -/
def k6ptEqY (X Y Z : Type) : X × Y × Z ≃ Y × X × Z where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(x, y, z) ↦ (z, x, y)`: read `μ` with labels `z`, start `x`, end `y`. -/
def k6ptEqZ (X Y Z : Type) : X × Y × Z ≃ Z × X × Y where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `2^r - 1` is odd for `r ≥ 1` (the length of the `r`-step path trick). -/
theorem k6pt_odd {r : ℕ} (hr : 1 ≤ r) : Odd (2 ^ r - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨2 ^ s - 1, ?_⟩
  have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [pow_add, pow_one]
  omega

theorem k6pt_odd_three : Odd 3 := ⟨1, rfl⟩

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- `μ` as a distribution on `Γ × Σ × Φ`: the roles (label, start, end) of the `y` path trick. -/
def k6ptViewY (μ : FinProb (X × Y × Z)) : FinProb (Y × X × Z) := k6ptPerm (k6ptEqY X Y Z) μ

/-- `μ` as a distribution on `Φ × Σ × Γ`: the roles (label, start, end) of the `z` path trick. -/
def k6ptViewZ (μ : FinProb (X × Y × Z)) : FinProb (Z × X × Y) := k6ptPerm (k6ptEqZ X Y Z) μ

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem k6ptViewY_prob (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    (k6ptViewY μ).prob (y, x, z) = μ.prob (x, y, z) := rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem k6ptViewZ_prob (μ : FinProb (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    (k6ptViewZ μ).prob (z, x, y) = μ.prob (x, y, z) := rfl

/-- `Σ⁺` of the `x` path trick: the label words that occur (the support of the `x`-marginal). -/
abbrev K6ptSigPlus (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) : Type :=
  PathX μ (2 ^ r - 1) (k6pt_odd hr)

/-- `Γ⁺` of the `y` path trick. -/
abbrev K6ptGamPlus (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) : Type :=
  PathX (k6ptViewY μ) (2 ^ r - 1) (k6pt_odd hr)

/-- `Φ⁺` of the `z` path trick. -/
abbrev K6ptPhiPlus (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) : Type :=
  PathX (k6ptViewZ μ) (2 ^ r - 1) (k6pt_odd hr)

/-- CSP_6 `def:pathtrick`, `x` path trick (labels `x`, start `y₁ ∼ μ_y`, end `z`): it IS the walk
distribution `pathTrick` of paper IV for `ℓ = 2^r - 1` (same object, reused). The law of
`((x₁, x₁', …, x_{2^{r-1}}), y₁, z_{2^{r-1}})` for the process of the source. -/
def k6ptTrickX (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    FinProb (K6ptSigPlus μ r hr × Y × Z) :=
  pathTrick μ (2 ^ r - 1) (k6pt_odd hr)

/-- CSP_6 `def:pathtrick`, `y` path trick: labels `y`, start `x₁ ∼ μ_x`, end `z`;
sample `x₁ ∼ μ_x`, `(y₁, z₁) ∼ μ | x = x₁`, `(y₁', x₂) ∼ μ | z = z₁`, …; output
`(x₁, (y₁, y₁', …), z_end) ∈ Σ × Γ⁺ × Φ`. -/
def k6ptTrickY (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    FinProb (X × K6ptGamPlus μ r hr × Z) :=
  k6ptPerm (k6ptEqY (K6ptGamPlus μ r hr) X Z) (pathTrick (k6ptViewY μ) (2 ^ r - 1) (k6pt_odd hr))

/-- CSP_6 `def:pathtrick`, `z` path trick: labels `z`, start `x₁ ∼ μ_x`, end `y`;
output `(x₁, y_end, (z₁, z₁', …)) ∈ Σ × Γ × Φ⁺`. -/
def k6ptTrickZ (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    FinProb (X × Y × K6ptPhiPlus μ r hr) :=
  k6ptPerm (k6ptEqZ X Y (K6ptPhiPlus μ r hr)).symm
    (pathTrick (k6ptViewZ μ) (2 ^ r - 1) (k6pt_odd hr))

theorem k6ptTrickY_prob (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) (x : X)
    (w : K6ptGamPlus μ r hr) (z : Z) :
    (k6ptTrickY μ r hr).prob (x, w, z) = pathWeight (k6ptViewY μ) (2 ^ r - 1) (k6pt_odd hr) w.1 x z :=
  rfl

theorem k6ptTrickZ_prob (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) (x : X) (y : Y)
    (w : K6ptPhiPlus μ r hr) :
    (k6ptTrickZ μ r hr).prob (x, y, w) = pathWeight (k6ptViewZ μ) (2 ^ r - 1) (k6pt_odd hr) w.1 x y :=
  rfl


omit [DecidableEq Y] in
/-- `|Γ⁺| ≤ |Γ|^{2^r - 1}`: the alphabet sizes entering the thresholds of `lemma:suppmu` depend only on
`r` and `|Γ|`. -/
theorem k6pt_card_gamPlus_le (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (K6ptGamPlus μ r hr) ≤ Fintype.card Y ^ (2 ^ r - 1) := by
  calc Fintype.card (K6ptGamPlus μ r hr) ≤ Fintype.card (Fin (2 ^ r - 1) → Y) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card Y ^ (2 ^ r - 1) := by simp

omit [DecidableEq Z] in
/-- `|Φ⁺| ≤ |Φ|^{2^r - 1}`. -/
theorem k6pt_card_phiPlus_le (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (K6ptPhiPlus μ r hr) ≤ Fintype.card Z ^ (2 ^ r - 1) := by
  calc Fintype.card (K6ptPhiPlus μ r hr) ≤ Fintype.card (Fin (2 ^ r - 1) → Z) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card Z ^ (2 ^ r - 1) := by simp

omit [DecidableEq X] in
/-- `|Σ⁺| ≤ |Σ|^{2^r - 1}`. -/
theorem k6pt_card_sigPlus_le (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (K6ptSigPlus μ r hr) ≤ Fintype.card X ^ (2 ^ r - 1) := by
  calc Fintype.card (K6ptSigPlus μ r hr) ≤ Fintype.card (Fin (2 ^ r - 1) → X) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card X ^ (2 ^ r - 1) := by simp

section K6ptCompose
variable (μ : FinProb (X × Y × Z)) (r₁ : ℕ) (hr₁ : 1 ≤ r₁) (r₂ : ℕ) (hr₂ : 1 ≤ r₂)

/-- `Γ⁺` of the composite. -/
abbrev K6ptGam : Type := K6ptGamPlus μ r₁ hr₁

/-- `μ'`: after the `y` path trick with parameter `r₁`. -/
def k6ptMu1 : FinProb (X × K6ptGam μ r₁ hr₁ × Z) := k6ptTrickY μ r₁ hr₁

/-- `Φ⁺` of the composite (the `z` path trick is applied to `μ'`). -/
abbrev K6ptPhi : Type := K6ptPhiPlus (k6ptMu1 μ r₁ hr₁) r₂ hr₂

/-- `μ''`: after the `z` path trick with parameter `r₂`. -/
def k6ptMu2 : FinProb (X × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂) :=
  k6ptTrickZ (k6ptMu1 μ r₁ hr₁) r₂ hr₂

/-- `Σ⁺ ⊆ Σ³` of the composite. -/
abbrev K6ptSig : Type := PathX (k6ptMu2 μ r₁ hr₁ r₂ hr₂) 3 k6pt_odd_three

/-- `μ⁺` of CSP_6 `eq:3path`: `y` path trick (`r₁`), then `z` path trick (`r₂`), then `x` path trick
with `r = 2` (`ℓ = 2² - 1 = 3`), each applied to the previous distribution. -/
def k6ptMuPlus :
    FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂) :=
  pathTrick (k6ptMu2 μ r₁ hr₁ r₂ hr₂) 3 k6pt_odd_three

end K6ptCompose
end K6ptDefs

/- ### Support layer: `#apply-path-keeps-connectedness`, `lemma:suppmu`, `#mu-minus` -/
section K6ptSupport
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
private lemma k6pt_exists_support (μ : FinProb (X × Y × Z)) : ∃ p, p ∈ μ.support := by
  by_contra hne
  have : ∀ p, μ.prob p = 0 := fun p => by
    by_contra h0; exact hne ⟨p, h0⟩
  have h1 := μ.sum_eq_one
  simp [this] at h1

/-- an odd walk of `2N+1` steps with positive weight -/
private def k6ptQpos (μ : FinProb (X × Y × Z)) (N : ℕ) (y : Y) (z : Z) : Prop :=
  ∃ xs : List X, xs.length = 2 * N + 1 ∧ 0 < walkYZ μ xs y z

private lemma k6pt_walk_prepend_pos (μ : FinProb (X × Y × Z)) {y y' : Y} {z z' : Z} {x₁ x₂ : X}
    {xs : List X} (hpos : 0 < walkYZ μ xs y' z) (h1 : μ.prob (x₁, y, z') ≠ 0)
    (h2 : μ.prob (x₂, y', z') ≠ 0) : 0 < walkYZ μ (x₁ :: x₂ :: xs) y z := by
  rw [walkYZ, Matrix.mul_apply]
  have hnn : ∀ y'', 0 ≤ (stepYZ μ x₁ * stepZY μ x₂) y y'' * walkYZ μ xs y'' z := fun y'' => by
    refine mul_nonneg ?_ (walkYZ_nonneg μ _ _ _)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z'' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y'' _ => hnn y'') (Finset.mem_univ y'))
  refine mul_pos ?_ hpos
  rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (stepYZ_pos μ h1) (stepZY_pos μ h2))
    (Finset.single_le_sum (f := fun z'' => stepYZ μ x₁ y z'' * stepZY μ x₂ z'' y')
      (fun z'' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
      (Finset.mem_univ z'))

private lemma k6ptQpos_zero (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z}
    (h : μ.prob (x, y, z) ≠ 0) : k6ptQpos μ 0 y z :=
  ⟨[x], rfl, by simpa [walkYZ] using stepYZ_pos μ h⟩

private lemma k6ptQpos_prepend (μ : FinProb (X × Y × Z)) {N : ℕ} {y y' : Y} {z z' : Z}
    {x₁ x₂ : X} (hQ : k6ptQpos μ N y' z) (h1 : μ.prob (x₁, y, z') ≠ 0)
    (h2 : μ.prob (x₂, y', z') ≠ 0) : k6ptQpos μ (N + 1) y z := by
  obtain ⟨xs, hlen, hpos⟩ := hQ
  exact ⟨x₁ :: x₂ :: xs, by simp [hlen]; ring, k6pt_walk_prepend_pos μ hpos h1 h2⟩

private lemma k6ptQpos_mono (μ : FinProb (X × Y × Z)) {y : Y} {z : Z}
    (he : ∃ x z', μ.prob (x, y, z') ≠ 0) {N : ℕ} (hQ : k6ptQpos μ N y z) :
    ∀ k, k6ptQpos μ (N + k) y z := by
  obtain ⟨x, z', hx⟩ := he
  intro k
  induction k with
  | zero => simpa using hQ
  | succ k ih => exact k6ptQpos_prepend μ ih hx hx

private lemma k6pt_walk_claim (μ : FinProb (X × Y × Z)) :
    ∀ (u v : Y ⊕ Z) (p : (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ μ.support ∧ a = Sum.inl y ∧ b = Sum.inr z).Walk u v), ∀ z, v = Sum.inr z →
      (∀ y, u = Sum.inl y → ∃ N, p.length = 2 * N + 1 ∧ k6ptQpos μ N y z) ∧
      (∀ z0, u = Sum.inr z0 → (p.length = 0 ∧ z0 = z) ∨
        ∃ N, p.length = 2 * N + 2 ∧ ∃ y1 x, μ.prob (x, y1, z0) ≠ 0 ∧ k6ptQpos μ N y1 z) := by
  intro u v p
  induction p with
  | nil =>
    intro z hv
    refine ⟨fun y hy => ?_, fun z0 hz0 => ?_⟩
    · rw [hv] at hy; cases hy
    · rw [hv] at hz0
      exact Or.inl ⟨rfl, (Sum.inr.inj hz0).symm⟩
  | @cons u v w hadj p ih =>
    intro z hw
    have ihv := ih z hw
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x, y, z', hm, rfl, rfl⟩ | ⟨x, y, z', hm, rfl, rfl⟩⟩
    · refine ⟨fun y1 hy1 => ?_, fun z0 hz0 => by cases hz0⟩
      have hy1' : y1 = y := (Sum.inl.inj hy1).symm
      subst hy1'
      rcases ihv.2 z' rfl with ⟨hl, hz⟩ | ⟨N, hl, y2, x', hx', hQ⟩
      · refine ⟨0, by simp [hl], ?_⟩
        subst hz
        exact k6ptQpos_zero μ hm
      · exact ⟨N + 1, by simp [hl]; ring, k6ptQpos_prepend μ hQ hm hx'⟩
    · refine ⟨fun y1 hy1 => (by cases hy1), fun z0 hz0 => ?_⟩
      have hz0' : z0 = z' := (Sum.inr.inj hz0).symm
      subst hz0'
      obtain ⟨N, hl, hQ⟩ := ihv.1 y rfl
      exact Or.inr ⟨N, by simp [hl], y, x, hm, hQ⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
private lemma k6pt_Y_has_edge (μ : FinProb (X × Y × Z)) (z0 : Z)
    (h3 : (SimpleGraph.fromRel fun (a : Y ⊕ Z) b =>
        ∃ x y z, (x, y, z) ∈ μ.support ∧ a = Sum.inl y ∧ b = Sum.inr z).Connected) (y : Y) :
    ∃ x z, μ.prob (x, y, z) ≠ 0 := by
  obtain ⟨p⟩ := h3.preconnected (Sum.inl y) (Sum.inr z0)
  cases p with
  | cons hadj _ =>
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x, y', z, hm, h1, h2⟩ | ⟨x, y', z, hm, h1, h2⟩⟩
    · cases h1; exact ⟨x, z, hm⟩
    · cases h2

private lemma k6pt_pathWeight3_ne (μ : FinProb (X × Y × Z)) (hℓ : Odd 3) {x₁ x₂ x₃ : X}
    {y y₂ : Y} {z z₁ : Z} (h1 : μ.prob (x₁, y, z₁) ≠ 0) (h2 : μ.prob (x₂, y₂, z₁) ≠ 0)
    (h3 : μ.prob (x₃, y₂, z) ≠ 0) : pathWeight μ 3 hℓ ![x₁, x₂, x₃] y z ≠ 0 := by
  have hm : 0 < margY μ y :=
    lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg _) (Ne.symm h1)) (prob_le_margY μ x₁ y z₁)
  have hw : walkYZ μ (List.ofFn ![x₁, x₂, x₃]) y z = walkYZ μ [x₁, x₂, x₃] y z := by
    simp [List.ofFn_succ]
  unfold pathWeight
  rw [hw]
  refine (mul_pos hm ?_).ne'
  exact k6pt_walk_prepend_pos μ (xs := [x₃]) (by simpa [walkYZ] using stepYZ_pos μ h3) h1 h2

/-- Explicit-threshold completeness of the walk distribution of paper IV (with an explicit threshold): if the
`Γ–Φ` graph of `μ` is connected, every odd `ℓ ≥ |Γ| + |Φ| - 1` joins every `y ∈ Γ` to every `z ∈ Φ`. -/
theorem k6pt_pathTrick_complete (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (h : PairwiseConnected3 μ.support) (hℓ' : Fintype.card Y + Fintype.card Z ≤ ℓ + 1)
    (y : Y) (z : Z) : ∃ w : PathX μ ℓ hℓ, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support := by
  obtain ⟨p0, hp0⟩ := k6pt_exists_support μ
  obtain ⟨-, -, h3⟩ := (pairwiseConnected3_iff _).1 h
  obtain ⟨p, hpath, -⟩ := h3.exists_path_of_dist (Sum.inl y) (Sum.inr z)
  have hlt := hpath.length_lt
  rw [Fintype.card_sum] at hlt
  obtain ⟨N, hN, hQ⟩ := (k6pt_walk_claim μ _ _ p z rfl).1 y rfl
  obtain ⟨n, hn⟩ := id hℓ
  have hNn : N + (n - N) = n := by omega
  have hedge := k6pt_Y_has_edge μ p0.2.2 h3 y
  obtain ⟨xs, hlen, hpos⟩ := hNn ▸ k6ptQpos_mono μ hedge hQ (n - N)
  obtain ⟨x, z', hxz⟩ := hedge
  have hm : 0 < margY μ y :=
    lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg _) (Ne.symm hxz)) (prob_le_margY μ x y z')
  let w : Fin ℓ → X := fun i => xs[i.1]'(by have := i.2; omega)
  have hw : List.ofFn w = xs := by
    apply List.ext_getElem
    · simp [hlen, hn]
    · intro i h1 h2; simp [w]
  have hne : pathWeight μ ℓ hℓ w y z ≠ 0 := by
    unfold pathWeight
    rw [hw]
    exact (mul_pos hm hpos).ne'
  exact ⟨⟨w, y, z, hne⟩, hne⟩

private lemma k6pt_conn_iff_of_iff {V : Type} (R R' : V → V → Prop) (h : ∀ a b, R a b ↔ R' a b) :
    (SimpleGraph.fromRel R).Connected ↔ (SimpleGraph.fromRel R').Connected := by
  have : R = R' := funext₂ fun a b => propext (h a b)
  subst this
  exact Iff.rfl

private lemma k6pt_conn_swap {A B : Type} (R : A → B → Prop) :
    (SimpleGraph.fromRel fun (a : A ⊕ B) b => ∃ x y, R x y ∧ a = Sum.inl x ∧ b = Sum.inr y).Connected ↔
    (SimpleGraph.fromRel fun (b : B ⊕ A) a => ∃ x y, R x y ∧ b = Sum.inl y ∧ a = Sum.inr x).Connected := by
  have iso : (SimpleGraph.fromRel fun (a : A ⊕ B) b => ∃ x y, R x y ∧ a = Sum.inl x ∧ b = Sum.inr y) ≃g
      (SimpleGraph.fromRel fun (b : B ⊕ A) a => ∃ x y, R x y ∧ b = Sum.inl y ∧ a = Sum.inr x) :=
    { toEquiv := Equiv.sumComm _ _
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.fromRel_adj, Equiv.sumComm_apply]
        rcases u with u | u <;> rcases v with v | v <;> simp }
  exact iso.connected_iff

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
private lemma k6pt_mem_eqY (S : Set (X × Y × Z)) (a : Y) (b : X) (c : Z) :
    (a, b, c) ∈ k6ptEqY X Y Z '' S ↔ (b, a, c) ∈ S := by
  rw [Equiv.image_eq_preimage_symm]; rfl

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
private lemma k6pt_mem_eqZ (S : Set (X × Y × Z)) (a : Z) (b : X) (c : Y) :
    (a, b, c) ∈ k6ptEqZ X Y Z '' S ↔ (b, c, a) ∈ S := by
  rw [Equiv.image_eq_preimage_symm]; rfl

theorem k6pt_pairwiseConnected3_eqY (S : Set (X × Y × Z)) :
    PairwiseConnected3 S ↔ PairwiseConnected3 (k6ptEqY X Y Z '' S) := by
  rw [pairwiseConnected3_iff, pairwiseConnected3_iff]
  simp only [k6pt_mem_eqY]
  have e1 := k6pt_conn_swap (fun (x : X) (y : Y) => ∃ z, (x, y, z) ∈ S)
  have c1 := k6pt_conn_iff_of_iff
    (fun (a : X ⊕ Y) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y)
    (fun (a : X ⊕ Y) b => ∃ x y, (∃ z, (x, y, z) ∈ S) ∧ a = Sum.inl x ∧ b = Sum.inr y)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨x, y, ⟨z, hs⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨z, hs⟩, rfl, rfl⟩; exact ⟨x, y, z, hs, rfl, rfl⟩)
  have c2 := k6pt_conn_iff_of_iff
    (fun (a : Y ⊕ X) b => ∃ x y z, (y, x, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y)
    (fun (b : Y ⊕ X) a => ∃ x y, (∃ z, (x, y, z) ∈ S) ∧ b = Sum.inl y ∧ a = Sum.inr x)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, ⟨z, hs⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨z, hs⟩, rfl, rfl⟩; exact ⟨y, x, z, hs, rfl, rfl⟩)
  have c3 := k6pt_conn_iff_of_iff
    (fun (a : Y ⊕ Z) b => ∃ x y z, (y, x, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z)
    (fun (a : Y ⊕ Z) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, z, hs, rfl, rfl⟩
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, z, hs, rfl, rfl⟩)
  have c4 := k6pt_conn_iff_of_iff
    (fun (a : X ⊕ Z) b => ∃ x y z, (y, x, z) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z)
    (fun (a : X ⊕ Z) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, z, hs, rfl, rfl⟩
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, z, hs, rfl, rfl⟩)
  rw [c1, c2, c3, c4, ← e1]
  tauto

theorem k6pt_pairwiseConnected3_eqZ (S : Set (X × Y × Z)) :
    PairwiseConnected3 S ↔ PairwiseConnected3 (k6ptEqZ X Y Z '' S) := by
  rw [pairwiseConnected3_iff, pairwiseConnected3_iff]
  simp only [k6pt_mem_eqZ]
  have e1 := k6pt_conn_swap (fun (x : X) (z : Z) => ∃ y, (x, y, z) ∈ S)
  have e2 := k6pt_conn_swap (fun (y : Y) (z : Z) => ∃ x, (x, y, z) ∈ S)
  have c1 := k6pt_conn_iff_of_iff
    (fun (a : X ⊕ Z) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z)
    (fun (a : X ⊕ Z) b => ∃ x z, (∃ y, (x, y, z) ∈ S) ∧ a = Sum.inl x ∧ b = Sum.inr z)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨x, z, ⟨y, hs⟩, rfl, rfl⟩
      · rintro ⟨x, z, ⟨y, hs⟩, rfl, rfl⟩; exact ⟨x, y, z, hs, rfl, rfl⟩)
  have c2 := k6pt_conn_iff_of_iff
    (fun (a : Z ⊕ X) b => ∃ x y z, (y, z, x) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y)
    (fun (b : Z ⊕ X) a => ∃ x z, (∃ y, (x, y, z) ∈ S) ∧ b = Sum.inl z ∧ a = Sum.inr x)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, x, ⟨z, hs⟩, rfl, rfl⟩
      · rintro ⟨x, z, ⟨y, hs⟩, rfl, rfl⟩; exact ⟨z, x, y, hs, rfl, rfl⟩)
  have c3 := k6pt_conn_iff_of_iff
    (fun (a : Y ⊕ Z) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z)
    (fun (a : Y ⊕ Z) b => ∃ y z, (∃ x, (x, y, z) ∈ S) ∧ a = Sum.inl y ∧ b = Sum.inr z)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, z, ⟨x, hs⟩, rfl, rfl⟩
      · rintro ⟨y, z, ⟨x, hs⟩, rfl, rfl⟩; exact ⟨x, y, z, hs, rfl, rfl⟩)
  have c4 := k6pt_conn_iff_of_iff
    (fun (a : Z ⊕ Y) b => ∃ x y z, (y, z, x) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr z)
    (fun (b : Z ⊕ Y) a => ∃ y z, (∃ x, (x, y, z) ∈ S) ∧ b = Sum.inl z ∧ a = Sum.inr y)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨z, x, ⟨y, hs⟩, rfl, rfl⟩
      · rintro ⟨y, z, ⟨x, hs⟩, rfl, rfl⟩; exact ⟨z, x, y, hs, rfl, rfl⟩)
  have c5 := k6pt_conn_iff_of_iff
    (fun (a : X ⊕ Y) b => ∃ x y z, (x, y, z) ∈ S ∧ a = Sum.inl x ∧ b = Sum.inr y)
    (fun (a : X ⊕ Y) b => ∃ x y z, (y, z, x) ∈ S ∧ a = Sum.inl y ∧ b = Sum.inr z)
    (fun a b => by
      constructor
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨z, x, y, hs, rfl, rfl⟩
      · rintro ⟨x, y, z, hs, rfl, rfl⟩; exact ⟨y, z, x, hs, rfl, rfl⟩)
  rw [c1, c2, c3, c4, c5, ← e1, ← e2]
  tauto

/-- CSP_6 `lemma:suppmu#apply-path-keeps-connectedness`, `x` path trick. -/
theorem k6pt_trickX_keeps (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (r : ℕ) (hr : 1 ≤ r) :
    PairwiseConnected3 (k6ptTrickX μ r hr).support ∧
      (Fintype.card Y + Fintype.card Z ≤ 2 ^ r → ∀ (y : Y) (z : Z),
        ∃ w : K6ptSigPlus μ r hr, (w, y, z) ∈ (k6ptTrickX μ r hr).support) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  unfold k6ptTrickX
  refine ⟨pathTrick_pairwiseConnected μ (k6pt_odd hr) h, fun hle y z => ?_⟩
  exact k6pt_pathTrick_complete μ (k6pt_odd hr) h (by omega) y z

/-- the same for the `y` path trick: `supp μ'_{x,z} = Σ × Φ` once `|Σ| + |Φ| ≤ 2^r`. -/
theorem k6pt_trickY_keeps (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (r : ℕ) (hr : 1 ≤ r) :
    PairwiseConnected3 (k6ptTrickY μ r hr).support ∧
      (Fintype.card X + Fintype.card Z ≤ 2 ^ r → ∀ (x : X) (z : Z),
        ∃ w : K6ptGamPlus μ r hr, (x, w, z) ∈ (k6ptTrickY μ r hr).support) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hV : PairwiseConnected3 (k6ptViewY μ).support := by
    unfold k6ptViewY
    rw [k6ptPerm_support]
    exact (k6pt_pairwiseConnected3_eqY _).1 h
  have hP := pathTrick_pairwiseConnected (k6ptViewY μ) (k6pt_odd hr) hV
  refine ⟨?_, fun hle x z => ?_⟩
  · unfold k6ptTrickY
    rw [k6ptPerm_support]
    exact (k6pt_pairwiseConnected3_eqY _).1 hP
  · obtain ⟨w, hw⟩ := k6pt_pathTrick_complete (k6ptViewY μ) (k6pt_odd hr) hV (by omega) x z
    refine ⟨w, ?_⟩
    unfold k6ptTrickY
    rw [k6ptPerm_support]
    exact ⟨(w, x, z), hw, rfl⟩

/-- the same for the `z` path trick: `supp μ''_{x,y} = Σ × Γ` once `|Σ| + |Γ| ≤ 2^r`. -/
theorem k6pt_trickZ_keeps (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (r : ℕ) (hr : 1 ≤ r) :
    PairwiseConnected3 (k6ptTrickZ μ r hr).support ∧
      (Fintype.card X + Fintype.card Y ≤ 2 ^ r → ∀ (x : X) (y : Y),
        ∃ w : K6ptPhiPlus μ r hr, (x, y, w) ∈ (k6ptTrickZ μ r hr).support) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hV : PairwiseConnected3 (k6ptViewZ μ).support := by
    unfold k6ptViewZ
    rw [k6ptPerm_support]
    exact (k6pt_pairwiseConnected3_eqZ _).1 h
  have hP := pathTrick_pairwiseConnected (k6ptViewZ μ) (k6pt_odd hr) hV
  refine ⟨?_, fun hle x y => ?_⟩
  · unfold k6ptTrickZ
    rw [k6ptPerm_support]
    rw [k6pt_pairwiseConnected3_eqZ, Equiv.image_symm_image]
    exact hP
  · obtain ⟨w, hw⟩ := k6pt_pathTrick_complete (k6ptViewZ μ) (k6pt_odd hr) hV (by omega) x y
    refine ⟨w, ?_⟩
    unfold k6ptTrickZ
    rw [k6ptPerm_support]
    exact ⟨(w, x, y), hw, rfl⟩

/-- CSP_6 `lemma:suppmu`: for all `a, b ∈ Σ` there are `y ∈ Γ⁺`, `z ∈ Φ⁺` with `((a,a,b), y, z)` and
`((b,a,a), y, z)` both in `supp μ⁺`. The thresholds are the corrected ones (`2^r ≥ |start| + |end|`). -/
theorem k6pt_suppmu (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : Fintype.card X + Fintype.card Z ≤ 2 ^ r₁)
    (h₂ : Fintype.card X + Fintype.card (K6ptGam μ r₁ hr₁) ≤ 2 ^ r₂) (a b : X) :
    ∃ (y : K6ptGam μ r₁ hr₁) (z : K6ptPhi μ r₁ hr₁ r₂ hr₂),
      (∃ w : K6ptSig μ r₁ hr₁ r₂ hr₂, w.1 = ![a, a, b] ∧
        (w, y, z) ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support) ∧
      (∃ w : K6ptSig μ r₁ hr₁ r₂ hr₂, w.1 = ![b, a, a] ∧
        (w, y, z) ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support) := by
  obtain ⟨hC1, hF1⟩ := k6pt_trickY_keeps μ hμ r₁ hr₁
  have hC1' : PairwiseConnected3 (k6ptMu1 μ r₁ hr₁).support := hC1
  obtain ⟨-, hF2⟩ := k6pt_trickZ_keeps (k6ptMu1 μ r₁ hr₁) hC1' r₂ hr₂
  obtain ⟨p0, -⟩ := k6pt_exists_support μ
  obtain ⟨ya, hya⟩ := hF1 h₁ a p0.2.2
  obtain ⟨yb, hyb⟩ := hF1 h₁ b p0.2.2
  have hya' : (k6ptMu1 μ r₁ hr₁).prob (a, ya, p0.2.2) ≠ 0 := hya
  have hyb' : (k6ptMu1 μ r₁ hr₁).prob (b, yb, p0.2.2) ≠ 0 := hyb
  have hodd := k6pt_odd hr₂
  have hpos : ∀ x y, (k6ptMu1 μ r₁ hr₁).prob (x, y, p0.2.2) ≠ 0 →
      0 < pathWeight (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) (2 ^ r₂ - 1) hodd (fun _ => p0.2.2) x y :=
    fun x y h => const_word_mem_pathWeight_pos _ hodd (by rw [k6ptViewZ_prob]; exact h)
  let zv : K6ptPhi μ r₁ hr₁ r₂ hr₂ := ⟨fun _ => p0.2.2, a, ya, (hpos a ya hya').ne'⟩
  have hzv : ∀ x y, (k6ptMu1 μ r₁ hr₁).prob (x, y, p0.2.2) ≠ 0 →
      (k6ptMu2 μ r₁ hr₁ r₂ hr₂).prob (x, y, zv) ≠ 0 := fun x y h => (hpos x y h).ne'
  obtain ⟨z', hz'⟩ := hF2 h₂ a yb
  have hz'' : (k6ptMu2 μ r₁ hr₁ r₂ hr₂).prob (a, yb, z') ≠ 0 := hz'
  refine ⟨yb, zv, ⟨⟨![a, a, b], yb, zv, ?_⟩, rfl, ?_⟩, ⟨⟨![b, a, a], yb, zv, ?_⟩, rfl, ?_⟩⟩
  · exact k6pt_pathWeight3_ne _ k6pt_odd_three hz'' hz'' (hzv b yb hyb')
  · exact k6pt_pathWeight3_ne _ k6pt_odd_three hz'' hz'' (hzv b yb hyb')
  · exact k6pt_pathWeight3_ne _ k6pt_odd_three (hzv b yb hyb') (hzv a ya hya') (hzv a ya hya')
  · exact k6pt_pathWeight3_ne _ k6pt_odd_three (hzv b yb hyb') (hzv a ya hya') (hzv a ya hya')

end K6ptSupport

section K6ptMuMinus
variable {X : Type} [Fintype X] [DecidableEq X]
variable {W B C : Type} [Fintype W] [Fintype B] [Fintype C]
variable [DecidableEq W] [DecidableEq B] [DecidableEq C]

private lemma k6pt_decomp {Ω : Type} [Fintype Ω] (ρ μm : FinProb Ω)
    (hs : ∀ p, 0 < μm.prob p → 0 < ρ.prob p) :
    ∃ (α : ℝ) (ν : FinProb Ω), 0 < α ∧ α ≤ 1 ∧
      ∀ p, ρ.prob p = α * μm.prob p + (1 - α) * ν.prob p := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := ρ.sum_eq_one
    simp at this
  let g : Ω → ℝ := fun p => if μm.prob p = 0 then 1 else ρ.prob p / μm.prob p
  let α : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty g)
  have hgpos : ∀ p, 0 < g p := by
    intro p
    by_cases h : μm.prob p = 0
    · simp [g, h]
    · have hμ : 0 < μm.prob p := lt_of_le_of_ne (μm.nonneg p) (Ne.symm h)
      simp only [g, h, ite_false]
      exact div_pos (hs p hμ) hμ
  have hα0 : 0 < α := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun p _ => hgpos p)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hle : ∀ p, α * μm.prob p ≤ ρ.prob p := by
    intro p
    by_cases h : μm.prob p = 0
    · simp [h, ρ.nonneg p]
    · have hμ : 0 < μm.prob p := lt_of_le_of_ne (μm.nonneg p) (Ne.symm h)
      have h1 : α ≤ ρ.prob p / μm.prob p :=
        calc α ≤ Finset.univ.inf' Finset.univ_nonempty g := min_le_right _ _
          _ ≤ g p := Finset.inf'_le _ (Finset.mem_univ p)
          _ = ρ.prob p / μm.prob p := by simp [g, h]
      calc α * μm.prob p ≤ (ρ.prob p / μm.prob p) * μm.prob p := by gcongr
        _ = ρ.prob p := by field_simp
  by_cases hα : α = 1
  · have heq : ∀ p, ρ.prob p = μm.prob p := by
      have hsum : ∑ p, (ρ.prob p - μm.prob p) = 0 := by
        rw [Finset.sum_sub_distrib, ρ.sum_eq_one, μm.sum_eq_one]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => sub_nonneg.2 (by simpa [hα] using hle p))).1 hsum
      intro p
      have := this p (Finset.mem_univ p)
      linarith
    exact ⟨α, ρ, hα0, hα1, fun p => by rw [hα, heq p]; ring⟩
  · have hα' : 0 < 1 - α := sub_pos.2 (lt_of_le_of_ne hα1 hα)
    refine ⟨α, ⟨fun p => (ρ.prob p - α * μm.prob p) / (1 - α),
      fun p => div_nonneg (sub_nonneg.2 (hle p)) hα'.le, ?_⟩, hα0, hα1, fun p => ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ρ.sum_eq_one,
        μm.sum_eq_one, mul_one]
      exact div_self hα'.ne'
    · show ρ.prob p = α * μm.prob p + (1 - α) * ((ρ.prob p - α * μm.prob p) / (1 - α))
      field_simp
      ring

/-- the middle letter `c ∈ {a, b}` selected by the coin `e` (`c = a` if `e`, else `c = b`). -/
def k6ptMid (a b : X) (e : Bool) : X := if e then a else b

/-- CSP_6 `thm:toswap#mu-minus` (general form): given a distribution `ρ` on `W × B × C`
(`W` the label words, `lab` the word of an atom) all of whose pairs `(a,b)` satisfy the conclusion
of `lemma:suppmu`, the exchange-symmetric component `μ⁻` exists, with `ρ = α μ⁻ + (1-α) ν`,
`0 < α ≤ 1`. -/
theorem k6pt_mu_minus_of_supp (ρ : FinProb (W × B × C)) (lab : W → Fin 3 → X)
    (hlab : Function.Injective lab)
    (hsupp : ∀ a b : X, ∃ (y : B) (z : C),
      (∃ w, lab w = ![a, a, b] ∧ (w, y, z) ∈ ρ.support) ∧
      (∃ w, lab w = ![b, a, a] ∧ (w, y, z) ∈ ρ.support)) :
    ∃ (pt : X × X × Bool → W × B × C) (μm ν : FinProb (W × B × C)) (α : ℝ),
      0 < α ∧ α ≤ 1 ∧
      (∀ t : X × X × Bool,
        lab (pt t).1 = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] ∧ pt t ∈ ρ.support ∧
        (∃ w', lab w' = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧ (w', (pt t).2) ∈ ρ.support) ∧
        (pt (t.2.1, t.1, !t.2.2)).2 = (pt t).2) ∧
      (∀ p, μm.prob p =
        ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
          (2 * (Fintype.card X : ℝ) ^ 2)) ∧
      (∀ (w w' : W) (y : B) (z : C), lab w' = ![lab w 2, lab w 1, lab w 0] →
        μm.prob (w', y, z) = μm.prob (w, y, z)) ∧
      (∀ a b : X, ∑ p ∈ univ.filter (fun p : W × B × C => lab p.1 0 = a ∧ lab p.1 2 = b),
        μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2) ∧
      (∀ p, ρ.prob p = α * μm.prob p + (1 - α) * ν.prob p) := by
  choose Sy Sz hyz using hsupp
  have key : ∀ t : X × X × Bool, ∃ w w' : W,
      lab w = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] ∧
      lab w' = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧
      (w, Sy (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2),
        Sz (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2)) ∈ ρ.support ∧
      (w', Sy (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2),
        Sz (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2)) ∈ ρ.support := by
    rintro ⟨a, b, e⟩
    cases e
    · obtain ⟨⟨w1, h1, m1⟩, ⟨w2, h2, m2⟩⟩ := hyz b a
      exact ⟨w2, w1, by simpa [k6ptMid] using h2, by simpa [k6ptMid] using h1,
        by simpa [k6ptMid] using m2, by simpa [k6ptMid] using m1⟩
    · obtain ⟨⟨w1, h1, m1⟩, ⟨w2, h2, m2⟩⟩ := hyz a b
      exact ⟨w1, w2, by simpa [k6ptMid] using h1, by simpa [k6ptMid] using h2,
        by simpa [k6ptMid] using m1, by simpa [k6ptMid] using m2⟩
  choose wp wq hwp hwq hmp hmq using key
  obtain ⟨pt, hpt1, hpt2, hpt3, hpt4⟩ : ∃ pt : X × X × Bool → W × B × C,
      (∀ t, lab (pt t).1 = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1]) ∧
      (∀ t, pt t ∈ ρ.support) ∧
      (∀ t, ∃ w', lab w' = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧ (w', (pt t).2) ∈ ρ.support) ∧
      (∀ t, (pt (t.2.1, t.1, !t.2.2)).2 = (pt t).2) := by
    refine ⟨fun t => (wp t, Sy (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2),
      Sz (k6ptMid t.1 t.2.1 t.2.2) (k6ptMid t.2.1 t.1 t.2.2)), hwp, hmp,
      fun t => ⟨wq t, hwq t, hmq t⟩, ?_⟩
    rintro ⟨a, b, e⟩
    cases e <;> simp [k6ptMid]
  have hW : Nonempty (W × B × C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := ρ.sum_eq_one
    simp at this
  have hXne : Nonempty X := ⟨lab hW.some.1 0⟩
  have hD : (0 : ℝ) < 2 * (Fintype.card X : ℝ) ^ 2 := by
    have : 0 < Fintype.card X := Fintype.card_pos
    positivity
  let μm : FinProb (W × B × C) :=
    { prob := fun p => ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
        (2 * (Fintype.card X : ℝ) ^ 2)
      nonneg := fun p => div_nonneg (Nat.cast_nonneg _) hD.le
      sum_eq_one := by
        rw [← Finset.sum_div, ← Nat.cast_sum,
          ← Finset.card_eq_sum_card_fiberwise (f := pt) (s := univ) (t := univ)
            (fun _ _ => Finset.mem_univ _)]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
        push_cast
        field_simp }
  have hμm : ∀ p, μm.prob p =
      ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
        (2 * (Fintype.card X : ℝ) ^ 2) := fun p => rfl
  have hs : ∀ p, 0 < μm.prob p → 0 < ρ.prob p := by
    intro p hp
    rw [hμm, div_pos_iff_of_pos_right hD] at hp
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by exact_mod_cast hp)
    rw [Finset.mem_filter] at ht
    have := hpt2 t
    rw [ht.2] at this
    exact lt_of_le_of_ne (ρ.nonneg p) (Ne.symm this)
  obtain ⟨α, ν, hα0, hα1, hdec⟩ := k6pt_decomp ρ μm hs
  have hrev : ∀ w w' : W, lab w' = ![lab w 2, lab w 1, lab w 0] →
      lab w = ![lab w' 2, lab w' 1, lab w' 0] := by
    intro w w' h
    rw [h]
    funext i
    fin_cases i <;> rfl
  have hmidτ : ∀ t : X × X × Bool, k6ptMid t.2.1 t.1 (!t.2.2) = k6ptMid t.1 t.2.1 t.2.2 := by
    rintro ⟨a, b, e⟩
    cases e <;> rfl
  have claim : ∀ (w w' : W) (y : B) (z : C) (t : X × X × Bool),
      lab w' = ![lab w 2, lab w 1, lab w 0] → pt t = (w, y, z) →
      pt (t.2.1, t.1, !t.2.2) = (w', y, z) := by
    intro w w' y z t hw hpt
    have h1 : lab w = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] := by
      rw [← hpt1 t, hpt]
    have h2 : lab w' = lab (pt (t.2.1, t.1, !t.2.2)).1 := by
      rw [hw, h1, hpt1, hmidτ]
      rfl
    have h3 : (pt (t.2.1, t.1, !t.2.2)).1 = w' := (hlab h2).symm
    have h4 : (pt (t.2.1, t.1, !t.2.2)).2 = (y, z) := by
      rw [hpt4, hpt]
    exact Prod.ext h3 h4
  have hcard : ∀ (w w' : W) (y : B) (z : C),
      lab w' = ![lab w 2, lab w 1, lab w 0] →
      (univ.filter fun t : X × X × Bool => pt t = (w', y, z)).card =
        (univ.filter fun t : X × X × Bool => pt t = (w, y, z)).card := by
    intro w w' y z hw
    refine Finset.card_bij (fun t _ => (t.2.1, t.1, !t.2.2)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, claim w' w y z t (hrev w w' hw) ht.2⟩
    · rintro ⟨a, b, e⟩ _ ⟨a', b', e'⟩ _ h
      simp only [Prod.mk.injEq, Bool.not_inj_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1; subst h2
      simp [h3]
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨(t.2.1, t.1, !t.2.2), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, claim w w' y z t hw ht.2⟩
      · obtain ⟨a, b, e⟩ := t
        simp
  have h0 : ∀ t, lab (pt t).1 0 = t.1 := fun t => by rw [hpt1 t]; rfl
  have h2 : ∀ t, lab (pt t).1 2 = t.2.1 := fun t => by rw [hpt1 t]; rfl
  refine ⟨pt, μm, ν, α, hα0, hα1, fun t => ⟨hpt1 t, hpt2 t, hpt3 t, hpt4 t⟩, hμm, ?_, ?_, hdec⟩
  · rintro w w' y z hw
    rw [hμm, hμm, hcard w w' y z hw]
  · intro a b
    set F : Finset (W × B × C) := univ.filter (fun p => lab p.1 0 = a ∧ lab p.1 2 = b) with hF
    have hsum : ∑ p ∈ F, (univ.filter fun t : X × X × Bool => pt t = p).card =
        (univ.filter fun t : X × X × Bool => pt t ∈ F).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := pt) (s := univ.filter fun t : X × X × Bool => pt t ∈ F)
        (t := F) (fun t ht => (Finset.mem_filter.1 ht).2)]
      refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨by rw [h]; exact hp, h⟩
      · exact fun h => h.2
    have hset : (univ.filter fun t : X × X × Bool => pt t ∈ F) = {(a, b, true), (a, b, false)} := by
      ext ⟨a', b', e⟩
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, h0, h2, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      cases e <;> simp [eq_comm]
    have hc : (univ.filter fun t : X × X × Bool => pt t ∈ F).card = 2 := by
      rw [hset]
      simp
    simp only [hμm]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum, hc]
    have : (Fintype.card X : ℝ) ≠ 0 := by
      have : 0 < Fintype.card X := Fintype.card_pos
      positivity
    push_cast
    field_simp

end K6ptMuMinus

section K6ptMuMinusK6
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- CSP_6 `thm:toswap#mu-minus` for `μ⁺` of `eq:3path` (hypotheses of `lemma:suppmu`). -/
theorem k6pt_mu_minus (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : Fintype.card X + Fintype.card Z ≤ 2 ^ r₁)
    (h₂ : Fintype.card X + Fintype.card (K6ptGam μ r₁ hr₁) ≤ 2 ^ r₂) :
    ∃ (pt : X × X × Bool → K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂)
      (μm ν : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂))
      (α : ℝ),
      0 < α ∧ α ≤ 1 ∧
      (∀ t : X × X × Bool,
        (pt t).1.1 = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] ∧
        pt t ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support ∧
        (∃ w' : K6ptSig μ r₁ hr₁ r₂ hr₂, w'.1 = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧
          (w', (pt t).2) ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support) ∧
        (pt (t.2.1, t.1, !t.2.2)).2 = (pt t).2) ∧
      (∀ p, μm.prob p =
        ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
          (2 * (Fintype.card X : ℝ) ^ 2)) ∧
      (∀ (w w' : K6ptSig μ r₁ hr₁ r₂ hr₂) (y : K6ptGam μ r₁ hr₁)
          (z : K6ptPhi μ r₁ hr₁ r₂ hr₂),
        w'.1 = ![w.1 2, w.1 1, w.1 0] → μm.prob (w', y, z) = μm.prob (w, y, z)) ∧
      (∀ a b : X, ∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
          K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a ∧ p.1.1 2 = b),
        μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2) ∧
      (∀ p, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p = α * μm.prob p + (1 - α) * ν.prob p) := by
  exact k6pt_mu_minus_of_supp (k6ptMuPlus μ r₁ hr₁ r₂ hr₂) (fun w => w.1) Subtype.val_injective
    (fun a b => k6pt_suppmu μ hμ hr₁ hr₂ h₁ h₂ a b)

end K6ptMuMinusK6

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.K6UniformAtoms -/
/-
# Track B: uniform constants, atoms of the path tricks (Supplement D)

Source: Supplement D (Lemma walk-atom, Lemma alphabet-bound,
Corollary three-tricks, Definition params, Lemma chain).

Formalization choices:
* `k6ptR1` is floored at `1` and uses the `+1` form `⌈log₂ (2/α + 1)⌉`; `k6ptR2` is the same rule at
  `α₁ = α ^ 2 ^ r₁`.
* The atom bound of a path trick is proved directly (a positive walk entry has a positive
  intermediate term with all step factors `≥ β`); the private `walk_claim` of
  `PathTrickEmbedding` is not needed.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

/- ### private helpers -/
section Helpers

private lemma atoms_card_mul_le {α ι : Type} [Fintype α] [Fintype ι] (ν : FinProb α) (f : ι → α)
    (hf : Function.Injective f) (hs : ∀ i, f i ∈ ν.support) {γ : ℝ}
    (hatom : ∀ p ∈ ν.support, γ ≤ ν.prob p) : (Fintype.card ι : ℝ) * γ ≤ 1 := by
  classical
  calc (Fintype.card ι : ℝ) * γ = ∑ _i : ι, γ := by simp
    _ ≤ ∑ i, ν.prob (f i) := Finset.sum_le_sum fun i _ => hatom _ (hs i)
    _ = ∑ p ∈ Finset.univ.image f, ν.prob p := (Finset.sum_image fun a _ b _ h => hf h).symm
    _ ≤ ∑ p, ν.prob p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ν.nonneg p
    _ = 1 := ν.sum_eq_one

private lemma perm_atom_ge {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (π : FinProb α)
    {γ : ℝ} (h : ∀ p ∈ π.support, γ ≤ π.prob p) :
    ∀ q ∈ (k6ptPerm e π).support, γ ≤ (k6ptPerm e π).prob q :=
  fun q hq => h (e.symm q) hq

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

private lemma exists_support_pt (μ : FinProb (X × Y × Z)) : ∃ p, p ∈ μ.support := by
  by_contra hne
  have : ∀ p, μ.prob p = 0 := fun p => by
    by_contra h0; exact hne ⟨p, h0⟩
  have h1 := μ.sum_eq_one
  simp [this] at h1

private lemma prob_le_one_pt {α : Type} [Fintype α] (ν : FinProb α) (p : α) : ν.prob p ≤ 1 := by
  rw [← ν.sum_eq_one]
  exact Finset.single_le_sum (f := ν.prob) (fun p _ => ν.nonneg p) (Finset.mem_univ p)

private lemma margY_le_one (μ : FinProb (X × Y × Z)) (y : Y) : margY μ y ≤ 1 := by
  rw [← sum_margY μ]
  exact Finset.single_le_sum (f := margY μ) (fun y _ => margY_nonneg μ y) (Finset.mem_univ y)

private lemma margZ_le_one (μ : FinProb (X × Y × Z)) (z : Z) : margZ μ z ≤ 1 := by
  have h : ∑ z, margZ μ z = 1 := by
    simp_rw [margZ_eq_sum]
    rw [← μ.sum_eq_one, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← h]
  exact Finset.single_le_sum (f := margZ μ) (fun z _ => margZ_nonneg μ z) (Finset.mem_univ z)

private lemma stepYZ_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) {x : X} {y : Y} {z : Z} (h : μ.prob (x, y, z) ≠ 0) :
    β ≤ stepYZ μ x y z := by
  have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
  have hm : 0 < margY μ y := lt_of_lt_of_le h0 (prob_le_margY μ x y z)
  have h1 := margY_le_one μ y
  have hb := hatom _ h
  have h2 : μ.prob (x, y, z) ≤ μ.prob (x, y, z) / margY μ y := by
    rw [le_div_iff₀ hm]; nlinarith
  exact hb.trans h2

private lemma stepZY_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) {x : X} {y : Y} {z : Z} (h : μ.prob (x, y, z) ≠ 0) :
    β ≤ stepZY μ x z y := by
  have h0 : 0 < μ.prob (x, y, z) := lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)
  have hm : 0 < margZ μ z := lt_of_lt_of_le h0 (prob_le_margZ μ x y z)
  have h1 := margZ_le_one μ z
  have hb := hatom _ h
  have h2 : μ.prob (x, y, z) ≤ μ.prob (x, y, z) / margZ μ z := by
    rw [le_div_iff₀ hm]; nlinarith
  exact hb.trans h2

private lemma prob_ne_of_stepYZ_pos (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z}
    (h : 0 < stepYZ μ x y z) : μ.prob (x, y, z) ≠ 0 := by
  intro h0
  simp [stepYZ, h0] at h

private lemma prob_ne_of_stepZY_pos (μ : FinProb (X × Y × Z)) {x : X} {y : Y} {z : Z}
    (h : 0 < stepZY μ x z y) : μ.prob (x, y, z) ≠ 0 := by
  intro h0
  simp [stepZY, h0] at h

private lemma exists_pos_of_sum_pos {ι : Type} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra hne
  push Not at hne
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => hne i))

private lemma both_pos_of_mul_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a * b) :
    0 < a ∧ 0 < b := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact absurd h1 (not_lt.2 ha)

private lemma support_X_has_pt (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (x : X) : ∃ y z, μ.prob (x, y, z) ≠ 0 := by
  obtain ⟨p0, -⟩ := exists_support_pt μ
  obtain ⟨h1, -, -⟩ := (pairwiseConnected3_iff _).1 h
  obtain ⟨p⟩ := h1.preconnected (Sum.inl x) (Sum.inr p0.2.1)
  cases p with
  | cons hadj _ =>
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x', y', z', hm, h1, h2⟩ | ⟨x', y', z', hm, h1, h2⟩⟩
    · cases h1; exact ⟨y', z', hm⟩
    · cases h2

private lemma support_Y_has_pt (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (y : Y) : ∃ x z, μ.prob (x, y, z) ≠ 0 := by
  obtain ⟨p0, -⟩ := exists_support_pt μ
  obtain ⟨-, -, h3⟩ := (pairwiseConnected3_iff _).1 h
  obtain ⟨p⟩ := h3.preconnected (Sum.inl y) (Sum.inr p0.2.2)
  cases p with
  | cons hadj _ =>
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x', y', z', hm, h1, h2⟩ | ⟨x', y', z', hm, h1, h2⟩⟩
    · cases h1; exact ⟨x', z', hm⟩
    · cases h2

private lemma support_Z_has_pt (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    (z : Z) : ∃ x y, μ.prob (x, y, z) ≠ 0 := by
  obtain ⟨p0, -⟩ := exists_support_pt μ
  obtain ⟨-, -, h3⟩ := (pairwiseConnected3_iff _).1 h
  obtain ⟨p⟩ := h3.preconnected (Sum.inr z) (Sum.inl p0.2.1)
  cases p with
  | cons hadj _ =>
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, ⟨x', y', z', hm, h1, h2⟩ | ⟨x', y', z', hm, h1, h2⟩⟩
    · cases h1
    · have : z = z' := Sum.inr.inj h2
      subst this
      exact ⟨x', y', hm⟩

end Helpers

/- ### Atoms of one trick -/
section WalkAtoms
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

theorem k6pt_margY_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) {y : Y} (hy : 0 < margY μ y) : β ≤ margY μ y := by
  have hex : ∃ p ∈ (Finset.univ.filter fun p : X × Y × Z => p.2.1 = y), 0 < μ.prob p := by
    by_contra hne
    push Not at hne
    have : margY μ y ≤ 0 := Finset.sum_nonpos hne
    linarith
  obtain ⟨p, hp, hpos⟩ := hex
  calc β ≤ μ.prob p := hatom p hpos.ne'
    _ ≤ margY μ y := Finset.single_le_sum (f := μ.prob) (fun p _ => μ.nonneg p) hp

theorem k6pt_margZ_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) {z : Z} (hz : 0 < margZ μ z) : β ≤ margZ μ z := by
  have hex : ∃ p ∈ (Finset.univ.filter fun p : X × Y × Z => p.2.2 = z), 0 < μ.prob p := by
    by_contra hne
    push Not at hne
    have : margZ μ z ≤ 0 := Finset.sum_nonpos hne
    linarith
  obtain ⟨p, hp, hpos⟩ := hex
  calc β ≤ μ.prob p := hatom p hpos.ne'
    _ ≤ margZ μ z := Finset.single_le_sum (f := μ.prob) (fun p _ => μ.nonneg p) hp

theorem k6pt_walkYZ_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (N : ℕ) (xs : List X) (hxs : xs.length = 2 * N + 1)
    (y : Y) (z : Z) (h : 0 < walkYZ μ xs y z) : β ^ (2 * N + 1) ≤ walkYZ μ xs y z := by
  induction N generalizing xs y z with
  | zero =>
    rcases xs with _ | ⟨x, _ | ⟨x2, rest⟩⟩
    · simp at hxs
    · have hs : walkYZ μ [x] y z = stepYZ μ x y z := by simp [walkYZ]
      rw [hs] at h ⊢
      simpa using stepYZ_ge μ hatom (prob_ne_of_stepYZ_pos μ h)
    · simp at hxs
  | succ N ih =>
    rcases xs with _ | ⟨x1, _ | ⟨x2, rest⟩⟩
    · simp at hxs
    · simp at hxs
    · have hlen : rest.length = 2 * N + 1 := by simp at hxs; omega
      rw [walkYZ, Matrix.mul_apply] at h ⊢
      obtain ⟨y', hy'⟩ := exists_pos_of_sum_pos h
      have hAnn : 0 ≤ (stepYZ μ x1 * stepZY μ x2) y y' := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun z'' _ =>
          mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _)
      obtain ⟨hA, hw⟩ := both_pos_of_mul_pos hAnn (walkYZ_nonneg μ _ _ _) hy'
      have ihy := ih rest hlen y' z hw
      have hA' := hA
      rw [Matrix.mul_apply] at hA'
      obtain ⟨z', hz'⟩ := exists_pos_of_sum_pos hA'
      obtain ⟨hs1, hs2⟩ := both_pos_of_mul_pos (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _) hz'
      have g1 := stepYZ_ge μ hatom (prob_ne_of_stepYZ_pos μ hs1)
      have g2 := stepZY_ge μ hatom (prob_ne_of_stepZY_pos μ hs2)
      have hAle : stepYZ μ x1 y z' * stepZY μ x2 z' y' ≤ (stepYZ μ x1 * stepZY μ x2) y y' := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun z'' => stepYZ μ x1 y z'' * stepZY μ x2 z'' y')
          (fun z'' _ => mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
          (Finset.mem_univ z')
      have hnn : ∀ y'', 0 ≤ (stepYZ μ x1 * stepZY μ x2) y y'' * walkYZ μ rest y'' z :=
        fun y'' => mul_nonneg (by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun z'' _ =>
            mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
          (walkYZ_nonneg μ _ _ _)
      calc β ^ (2 * (N + 1) + 1) = β * β * β ^ (2 * N + 1) := by ring
        _ ≤ (stepYZ μ x1 y z' * stepZY μ x2 z' y') * walkYZ μ rest y' z :=
          mul_le_mul (mul_le_mul g1 g2 hβ.le (stepYZ_nonneg μ _ _ _)) ihy (pow_pos hβ _).le
            (mul_nonneg (stepYZ_nonneg μ _ _ _) (stepZY_nonneg μ _ _ _))
        _ ≤ (stepYZ μ x1 * stepZY μ x2) y y' * walkYZ μ rest y' z :=
          mul_le_mul_of_nonneg_right hAle (walkYZ_nonneg μ _ _ _)
        _ ≤ ∑ y'', (stepYZ μ x1 * stepZY μ x2) y y'' * walkYZ μ rest y'' z :=
          Finset.single_le_sum (f := fun y'' =>
            (stepYZ μ x1 * stepZY μ x2) y y'' * walkYZ μ rest y'' z)
            (fun y'' _ => hnn y'') (Finset.mem_univ y')

theorem k6pt_pathTrick_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (ℓ : ℕ) (hℓ : Odd ℓ) :
    ∀ q ∈ (pathTrick μ ℓ hℓ).support, β ^ (ℓ + 1) ≤ (pathTrick μ ℓ hℓ).prob q := by
  rintro ⟨w, y, z⟩ hq
  have hq' : pathWeight μ ℓ hℓ w.1 y z ≠ 0 := hq
  obtain ⟨N, hN⟩ := id hℓ
  unfold pathWeight at hq'
  obtain ⟨hm0, hw0⟩ := mul_ne_zero_iff.1 hq'
  have hm : 0 < margY μ y := lt_of_le_of_ne (margY_nonneg μ y) (Ne.symm hm0)
  have hw : 0 < walkYZ μ (List.ofFn w.1) y z :=
    lt_of_le_of_ne (walkYZ_nonneg μ _ _ _) (Ne.symm hw0)
  have h1 := k6pt_margY_atom_ge μ hatom hm
  have h2 := k6pt_walkYZ_atom_ge μ hβ hatom N (List.ofFn w.1)
    (by rw [List.length_ofFn]; exact hN) y z hw
  show β ^ (ℓ + 1) ≤ margY μ y * walkYZ μ (List.ofFn w.1) y z
  calc β ^ (ℓ + 1) = β * β ^ (2 * N + 1) := by rw [hN]; ring
    _ ≤ margY μ y * walkYZ μ (List.ofFn w.1) y z := mul_le_mul h1 h2 (pow_pos hβ _).le hm.le

theorem k6pt_card_pathX_mul_le (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (ℓ : ℕ) (hℓ : Odd ℓ) :
    (Fintype.card (PathX μ ℓ hℓ) : ℝ) * β ^ (ℓ + 1) ≤ 1 := by
  have hs : ∀ w : PathX μ ℓ hℓ, ∃ y z, (w, y, z) ∈ (pathTrick μ ℓ hℓ).support := fun w => by
    obtain ⟨y, z, h⟩ := w.2
    exact ⟨y, z, h⟩
  choose fy fz hf using hs
  exact atoms_card_mul_le (pathTrick μ ℓ hℓ) (fun w => (w, fy w, fz w))
    (fun a b h => (Prod.mk.inj h).1) hf (k6pt_pathTrick_atom_ge μ hβ hatom ℓ hℓ)

/- ### Alphabet sizes -/

theorem k6pt_card_X_mul_atom_le (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    {β : ℝ} (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) : (Fintype.card X : ℝ) * β ≤ 1 := by
  have hs : ∀ x : X, ∃ y z, (x, y, z) ∈ μ.support := support_X_has_pt μ h
  choose fy fz hf using hs
  exact atoms_card_mul_le μ (fun x => (x, fy x, fz x)) (fun a b h => (Prod.mk.inj h).1) hf hatom

theorem k6pt_card_Y_mul_atom_le (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    {β : ℝ} (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) : (Fintype.card Y : ℝ) * β ≤ 1 := by
  have hs : ∀ y : Y, ∃ x z, (x, y, z) ∈ μ.support := support_Y_has_pt μ h
  choose fx fz hf using hs
  exact atoms_card_mul_le μ (fun y => (fx y, y, fz y))
    (fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).1) hf hatom

theorem k6pt_card_Z_mul_atom_le (μ : FinProb (X × Y × Z)) (h : PairwiseConnected3 μ.support)
    {β : ℝ} (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) : (Fintype.card Z : ℝ) * β ≤ 1 := by
  have hs : ∀ z : Z, ∃ x y, (x, y, z) ∈ μ.support := support_Z_has_pt μ h
  choose fx fy hf using hs
  exact atoms_card_mul_le μ (fun z => (fx z, fy z, z))
    (fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2) hf hatom

/- ### Atom adapters for the three tricks -/

theorem k6ptViewY_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) :
    ∀ p ∈ (k6ptViewY μ).support, β ≤ (k6ptViewY μ).prob p :=
  perm_atom_ge _ _ hatom

theorem k6ptViewZ_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ}
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) :
    ∀ p ∈ (k6ptViewZ μ).support, β ≤ (k6ptViewZ μ).prob p :=
  perm_atom_ge _ _ hatom

theorem k6ptTrickX_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    ∀ q ∈ (k6ptTrickX μ r hr).support, β ^ 2 ^ r ≤ (k6ptTrickX μ r hr).prob q := by
  have h := k6pt_pathTrick_atom_ge μ hβ hatom (2 ^ r - 1) (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact h

theorem k6ptTrickY_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    ∀ q ∈ (k6ptTrickY μ r hr).support, β ^ 2 ^ r ≤ (k6ptTrickY μ r hr).prob q := by
  have h := k6pt_pathTrick_atom_ge (k6ptViewY μ) hβ (k6ptViewY_atom_ge μ hatom) (2 ^ r - 1)
    (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact perm_atom_ge _ _ h

theorem k6ptTrickZ_atom_ge (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    ∀ q ∈ (k6ptTrickZ μ r hr).support, β ^ 2 ^ r ≤ (k6ptTrickZ μ r hr).prob q := by
  have h := k6pt_pathTrick_atom_ge (k6ptViewZ μ) hβ (k6ptViewZ_atom_ge μ hatom) (2 ^ r - 1)
    (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact perm_atom_ge _ _ h

theorem k6pt_card_sigPlus_mul_le (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    (Fintype.card (K6ptSigPlus μ r hr) : ℝ) * β ^ 2 ^ r ≤ 1 := by
  have h := k6pt_card_pathX_mul_le μ hβ hatom (2 ^ r - 1) (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact h

theorem k6pt_card_gamPlus_mul_le (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    (Fintype.card (K6ptGamPlus μ r hr) : ℝ) * β ^ 2 ^ r ≤ 1 := by
  have h := k6pt_card_pathX_mul_le (k6ptViewY μ) hβ (k6ptViewY_atom_ge μ hatom) (2 ^ r - 1)
    (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact h

theorem k6pt_card_phiPlus_mul_le (μ : FinProb (X × Y × Z)) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ μ.support, β ≤ μ.prob p) (r : ℕ) (hr : 1 ≤ r) :
    (Fintype.card (K6ptPhiPlus μ r hr) : ℝ) * β ^ 2 ^ r ≤ 1 := by
  have h := k6pt_card_pathX_mul_le (k6ptViewZ μ) hβ (k6ptViewZ_atom_ge μ hatom) (2 ^ r - 1)
    (k6pt_odd hr)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h
  exact h

end WalkAtoms

/- ### Parameters -/
section Params

/-- `r₁ = ⌈log₂(2/α + 1)⌉`, floored at `1` so that `1 ≤ r₁` holds without hypotheses. -/
def k6ptR1 (α : ℝ) : ℕ := max 1 (Nat.clog 2 ⌈2 / α + 1⌉₊)

/-- `r₂`: the same rule at `α₁ = α ^ 2 ^ r₁`. -/
def k6ptR2 (α : ℝ) : ℕ := k6ptR1 (α ^ 2 ^ k6ptR1 α)

/-- `N = 2 ^ (r₁ + r₂ + 2)`. -/
def k6ptN (r₁ r₂ : ℕ) : ℕ := 2 ^ (r₁ + r₂ + 2)

/-- `α_* = min(1/2, α ^ N)` for `r₁ = k6ptR1 α`, `r₂ = k6ptR2 α`. -/
def k6ptAlphaStar (α : ℝ) : ℝ := min (1 / 2) (α ^ k6ptN (k6ptR1 α) (k6ptR2 α))

theorem one_le_k6ptR1 (α : ℝ) : 1 ≤ k6ptR1 α := le_max_left _ _

theorem one_le_k6ptR2 (α : ℝ) : 1 ≤ k6ptR2 α := one_le_k6ptR1 _

theorem k6ptR1_spec {α : ℝ} (hα : 0 < α) : 2 / α + 1 ≤ 2 ^ k6ptR1 α := by
  have h1 : 2 / α + 1 ≤ (⌈2 / α + 1⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ⌈2 / α + 1⌉₊ ≤ 2 ^ Nat.clog 2 ⌈2 / α + 1⌉₊ := Nat.le_pow_clog (by norm_num) _
  have h3 : 2 ^ Nat.clog 2 ⌈2 / α + 1⌉₊ ≤ 2 ^ k6ptR1 α :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h4 : (⌈2 / α + 1⌉₊ : ℝ) ≤ ((2 ^ k6ptR1 α : ℕ) : ℝ) := by exact_mod_cast h2.trans h3
  calc 2 / α + 1 ≤ _ := h1
    _ ≤ _ := h4
    _ = 2 ^ k6ptR1 α := by push_cast; ring

theorem k6ptR2_spec {α : ℝ} (hα : 0 < α) : 2 / α ^ 2 ^ k6ptR1 α + 1 ≤ 2 ^ k6ptR2 α :=
  k6ptR1_spec (pow_pos hα _)

theorem sixteen_le_k6ptN {r₁ r₂ : ℕ} (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) : 16 ≤ k6ptN r₁ r₂ := by
  unfold k6ptN
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (r₁ + r₂ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem k6ptAlphaStar_pos {α : ℝ} (hα : 0 < α) : 0 < k6ptAlphaStar α :=
  lt_min (by norm_num) (pow_pos hα _)

theorem k6ptAlphaStar_le_half (α : ℝ) : k6ptAlphaStar α ≤ 1 / 2 := min_le_left _ _

end Params

/- ### The chain -/
section Chain
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/-- threshold `2 ^ r₁ ≥ |Σ| + |Φ|` of `k6pt_suppmu` from the atom bound and `2/α ≤ 2 ^ r₁`. -/
theorem k6pt_threshold_one (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support) {α : ℝ}
    (hα : 0 < α) (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) {r₁ : ℕ} (h : 2 / α ≤ 2 ^ r₁) :
    Fintype.card X + Fintype.card Z ≤ 2 ^ r₁ := by
  have hX := k6pt_card_X_mul_atom_le μ hμ hatom
  have hZ := k6pt_card_Z_mul_atom_le μ hμ hatom
  have h1 : (Fintype.card X : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα]; exact hX
  have h2 : (Fintype.card Z : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα]; exact hZ
  have : ((Fintype.card X + Fintype.card Z : ℕ) : ℝ) ≤ 2 ^ r₁ := by
    push_cast
    calc (Fintype.card X : ℝ) + Fintype.card Z ≤ 1 / α + 1 / α := add_le_add h1 h2
      _ = 2 / α := by ring
      _ ≤ 2 ^ r₁ := h
  exact_mod_cast this

/-- threshold `2 ^ r₂ ≥ |Σ| + |Γ⁺|` of `k6pt_suppmu` from `2/α₁ ≤ 2 ^ r₂`, `α₁ = α ^ 2 ^ r₁`. -/
theorem k6pt_threshold_two (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support) {α : ℝ}
    (hα : 0 < α) (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {r₂ : ℕ}
    (h : 2 / α ^ 2 ^ r₁ ≤ 2 ^ r₂) :
    Fintype.card X + Fintype.card (K6ptGam μ r₁ hr₁) ≤ 2 ^ r₂ := by
  obtain ⟨p0, hp0⟩ := exists_support_pt μ
  have hα1 : α ≤ 1 := (hatom p0 hp0).trans (prob_le_one_pt μ p0)
  have ha1 : 0 < α ^ 2 ^ r₁ := pow_pos hα _
  have ha1le : α ^ 2 ^ r₁ ≤ α := pow_le_of_le_one hα.le hα1 (by positivity)
  have hX := k6pt_card_X_mul_atom_le μ hμ hatom
  have hG := k6pt_card_gamPlus_mul_le μ hα hatom r₁ hr₁
  have h1 : (Fintype.card X : ℝ) ≤ 1 / α ^ 2 ^ r₁ := by
    have : (Fintype.card X : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα]; exact hX
    exact this.trans (one_div_le_one_div_of_le ha1 ha1le)
  have h2 : (Fintype.card (K6ptGam μ r₁ hr₁) : ℝ) ≤ 1 / α ^ 2 ^ r₁ := by
    rw [le_div_iff₀ ha1]; exact hG
  have : ((Fintype.card X + Fintype.card (K6ptGam μ r₁ hr₁) : ℕ) : ℝ) ≤ 2 ^ r₂ := by
    push_cast
    calc (Fintype.card X : ℝ) + Fintype.card (K6ptGam μ r₁ hr₁)
        ≤ 1 / α ^ 2 ^ r₁ + 1 / α ^ 2 ^ r₁ := add_le_add h1 h2
      _ = 2 / α ^ 2 ^ r₁ := by ring
      _ ≤ 2 ^ r₂ := h
  exact_mod_cast this

theorem k6ptMu1_atom_ge (μ : FinProb (X × Y × Z)) {α : ℝ} (hα : 0 < α)
    (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) :
    ∀ q ∈ (k6ptMu1 μ r₁ hr₁).support, α ^ 2 ^ r₁ ≤ (k6ptMu1 μ r₁ hr₁).prob q :=
  k6ptTrickY_atom_ge μ hα hatom r₁ hr₁

theorem k6ptMu2_atom_ge (μ : FinProb (X × Y × Z)) {α : ℝ} (hα : 0 < α)
    (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∀ q ∈ (k6ptMu2 μ r₁ hr₁ r₂ hr₂).support,
      (α ^ 2 ^ r₁) ^ 2 ^ r₂ ≤ (k6ptMu2 μ r₁ hr₁ r₂ hr₂).prob q :=
  k6ptTrickZ_atom_ge (k6ptMu1 μ r₁ hr₁) (pow_pos hα _) (k6ptMu1_atom_ge μ hα hatom hr₁) r₂ hr₂

/-- every atom of `μ⁺` is `≥ α ^ N`, `N = 2 ^ (r₁ + r₂ + 2)`; no connectivity is needed. -/
theorem k6ptMuPlus_atom_ge (μ : FinProb (X × Y × Z)) {α : ℝ} (hα : 0 < α)
    (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∀ q ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support,
      α ^ k6ptN r₁ r₂ ≤ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob q := by
  have h := k6pt_pathTrick_atom_ge (k6ptMu2 μ r₁ hr₁ r₂ hr₂) (pow_pos (pow_pos hα _) _)
    (k6ptMu2_atom_ge μ hα hatom hr₁ hr₂) 3 k6pt_odd_three
  have he : ((α ^ 2 ^ r₁) ^ 2 ^ r₂) ^ (3 + 1) = α ^ k6ptN r₁ r₂ := by
    rw [← pow_mul, ← pow_mul]
    unfold k6ptN
    congr 1
    ring
  rw [he] at h
  exact h

end Chain

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.K6UniformWeight -/
/-
# Track B: the uniform weight and the letter marginals (Supplement D)

Source: Supplement D (`prop:uniform-weight`, `lem:walk-stationary`, `lem:chain` (e)).

`k6pt_mu_minus_uniform` strengthens `k6pt_mu_minus` (same `pt`, `μm`, conjuncts
repeated verbatim) by the uniform weight `min (1/2) β` for any atom bound `β > 0` of `μ⁺`.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section UniformWeight
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/-- Supplement D Prop. uniform-weight (a)-(b): `k6pt_mu_minus` with the weight replaced by
`min (1/2) β`, for any `β > 0` that bounds the atoms of `μ⁺`. -/
theorem k6pt_mu_minus_uniform (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : Fintype.card X + Fintype.card Z ≤ 2 ^ r₁)
    (h₂ : Fintype.card X + Fintype.card (K6ptGam μ r₁ hr₁) ≤ 2 ^ r₂) {β : ℝ} (hβ : 0 < β)
    (hatom : ∀ p ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support, β ≤ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p) :
    ∃ (pt : X × X × Bool → K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂)
      (μm ν : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂)),
      (∀ t : X × X × Bool,
        (pt t).1.1 = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] ∧
        pt t ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support ∧
        (∃ w' : K6ptSig μ r₁ hr₁ r₂ hr₂, w'.1 = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧
          (w', (pt t).2) ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support) ∧
        (pt (t.2.1, t.1, !t.2.2)).2 = (pt t).2) ∧
      (∀ p, μm.prob p =
        ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
          (2 * (Fintype.card X : ℝ) ^ 2)) ∧
      (∀ (w w' : K6ptSig μ r₁ hr₁ r₂ hr₂) (y : K6ptGam μ r₁ hr₁)
          (z : K6ptPhi μ r₁ hr₁ r₂ hr₂),
        w'.1 = ![w.1 2, w.1 1, w.1 0] → μm.prob (w', y, z) = μm.prob (w, y, z)) ∧
      (∀ a b : X, ∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
          K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a ∧ p.1.1 2 = b),
        μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2) ∧
      (∀ p, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p =
        min (1 / 2) β * μm.prob p + (1 - min (1 / 2) β) * ν.prob p) := by
  obtain ⟨pt, μm, -, -, -, -, h1, h2, h3, h4, -⟩ := k6pt_mu_minus μ hμ hr₁ hr₂ h₁ h₂
  have hle1 : ∀ p, μm.prob p ≤ 1 := fun p =>
    calc μm.prob p ≤ ∑ q, μm.prob q :=
          Finset.single_le_sum (fun q _ => μm.nonneg q) (Finset.mem_univ p)
      _ = 1 := μm.sum_eq_one
  have hsupp : ∀ p, 0 < μm.prob p → p ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support := by
    intro p hp
    have hD : (0 : ℝ) < 2 * (Fintype.card X : ℝ) ^ 2 := by
      have hc : 0 < Fintype.card X := by
        by_contra hc
        have h0 : Fintype.card X = 0 := by omega
        rw [h2 p, h0] at hp
        simp at hp
      positivity
    rw [h2 p, div_pos_iff_of_pos_right hD] at hp
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by exact_mod_cast hp)
    rw [Finset.mem_filter] at ht
    have := (h1 t).2.1
    rw [ht.2] at this
    exact this
  set w : ℝ := min (1 / 2) β with hw
  have hw0 : 0 < w := lt_min (by norm_num) hβ
  have hw1 : w ≤ 1 / 2 := min_le_left _ _
  have hwβ : w ≤ β := min_le_right _ _
  have hw' : 0 < 1 - w := by linarith
  have hle : ∀ p, w * μm.prob p ≤ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p := by
    intro p
    by_cases h0 : μm.prob p = 0
    · rw [h0, mul_zero]; exact (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).nonneg p
    · have hp : 0 < μm.prob p := lt_of_le_of_ne (μm.nonneg p) (Ne.symm h0)
      calc w * μm.prob p ≤ w * 1 := by gcongr; exact hle1 p
        _ = w := mul_one w
        _ ≤ β := hwβ
        _ ≤ _ := hatom p (hsupp p hp)
  let ν : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂) :=
    { prob := fun p => ((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p - w * μm.prob p) / (1 - w)
      nonneg := fun p => div_nonneg (sub_nonneg.2 (hle p)) hw'.le
      sum_eq_one := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).sum_eq_one, μm.sum_eq_one, mul_one]
        exact div_self hw'.ne' }
  refine ⟨pt, μm, ν, h1, h2, h3, h4, fun p => ?_⟩
  show _ = w * μm.prob p + (1 - w) * (((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p - w * μm.prob p) / (1 - w))
  field_simp
  ring

/-- Helper: the discharge of the `hmirror` hypothesis of
`k6pt_swap_norm_step` from the first two conjuncts of `k6pt_mu_minus_uniform`. Public, used by
`K6ToswapUniform`. -/
theorem k6pt_mirror_of_mu_minus_uniform (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂)
    (pt : X × X × Bool → K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂)
    (μm : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂))
    (h1 : ∀ t : X × X × Bool,
        (pt t).1.1 = ![t.1, k6ptMid t.1 t.2.1 t.2.2, t.2.1] ∧
        pt t ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support ∧
        (∃ w' : K6ptSig μ r₁ hr₁ r₂ hr₂, w'.1 = ![t.2.1, k6ptMid t.1 t.2.1 t.2.2, t.1] ∧
          (w', (pt t).2) ∈ (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).support) ∧
        (pt (t.2.1, t.1, !t.2.2)).2 = (pt t).2)
    (h2 : ∀ p, μm.prob p =
        ((univ.filter fun t : X × X × Bool => pt t = p).card : ℝ) /
          (2 * (Fintype.card X : ℝ) ^ 2)) :
    ∀ (w : K6ptSig μ r₁ hr₁ r₂ hr₂) (y : K6ptGam μ r₁ hr₁) (z : K6ptPhi μ r₁ hr₁ r₂ hr₂),
      0 < μm.prob (w, y, z) →
      ∃ w' : K6ptSig μ r₁ hr₁ r₂ hr₂, (fun w : K6ptSig μ r₁ hr₁ r₂ hr₂ => w.1) w' =
        ![(fun w : K6ptSig μ r₁ hr₁ r₂ hr₂ => w.1) w 2, (fun w : K6ptSig μ r₁ hr₁ r₂ hr₂ => w.1) w 1,
          (fun w : K6ptSig μ r₁ hr₁ r₂ hr₂ => w.1) w 0] := by
  intro w y z hpos
  rw [h2] at hpos
  have hcard : 0 < (univ.filter fun t : X × X × Bool => pt t = (w, y, z)).card := by
    by_contra hc
    have : (univ.filter fun t : X × X × Bool => pt t = (w, y, z)).card = 0 := by omega
    rw [this] at hpos
    simp at hpos
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hcard
  have hpt : pt t = (w, y, z) := (Finset.mem_filter.1 ht).2
  obtain ⟨hw, -, ⟨w', hw', -⟩, -⟩ := h1 t
  refine ⟨w', ?_⟩
  rw [hpt] at hw
  simp only [hw']
  rw [hw]
  simp

end UniformWeight

/- ### Stationarity -/
section Stationarity
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/-- the first marginal `μ_x`. -/
def k6ptMargX (μ : FinProb (X × Y × Z)) (x : X) : ℝ := ∑ p with p.1 = x, μ.prob p

omit [DecidableEq Y] [DecidableEq Z] in
private lemma k6pt_margX_eq_sum (μ : FinProb (X × Y × Z)) (x : X) :
    k6ptMargX μ x = ∑ y, ∑ z, μ.prob (x, y, z) := by
  unfold k6ptMargX
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [Fintype.sum_prod_type]
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq X] in
private lemma k6pt_sum_pathX (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (G : (Fin ℓ → X) → Y → Z → ℝ)
    (hG : ∀ w, (¬ ∃ (y : Y) (z : Z), pathWeight μ ℓ hℓ w y z ≠ 0) → ∀ y z, G w y z = 0) :
    ∑ p : PathX μ ℓ hℓ × Y × Z, G p.1.1 p.2.1 p.2.2 =
      ∑ w : Fin ℓ → X, ∑ y, ∑ z, G w y z := by
  classical
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : Fin ℓ → X => ∃ (y : Y) (z : Z),
      pathWeight μ ℓ hℓ w y z ≠ 0) (p := fun w : Fin ℓ → X => ∃ (y : Y) (z : Z),
      pathWeight μ ℓ hℓ w y z ≠ 0) (fun w => by simp)
      (fun w => ∑ y, ∑ z, G w y z)]
  rw [Finset.sum_filter_of_ne]
  intro w _ hw
  by_contra hne
  exact hw (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => hG w hne y z)

private lemma k6pt_row_odd (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) (y : Y) :
    ∑ w : Fin ℓ → X, ∑ z, walkYZ μ (List.ofFn w) y z = if 0 < margY μ y then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hℓ
  exact sum_walkYZ_row μ m y

private lemma k6pt_margY_mul_ite (μ : FinProb (X × Y × Z)) (y : Y) :
    margY μ y * (if 0 < margY μ y then (1 : ℝ) else 0) = margY μ y := by
  by_cases h : 0 < margY μ y
  · simp [h]
  · have : margY μ y = 0 := le_antisymm (not_lt.mp h) (margY_nonneg μ y)
    simp [this]

theorem k6pt_pathTrick_start_marg (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) (y : Y) :
    ∑ q ∈ univ.filter (fun q : PathX μ ℓ hℓ × Y × Z => q.2.1 = y), (pathTrick μ ℓ hℓ).prob q =
      margY μ y := by
  rw [Finset.sum_filter]
  have e : ∀ q : PathX μ ℓ hℓ × Y × Z,
      (if q.2.1 = y then (pathTrick μ ℓ hℓ).prob q else 0) =
        (fun (w : Fin ℓ → X) (y' : Y) (z : Z) =>
          if y' = y then pathWeight μ ℓ hℓ w y' z else 0) q.1.1 q.2.1 q.2.2 := fun q => rfl
  have hG : ∀ w : Fin ℓ → X, (¬ ∃ (y' : Y) (z : Z), pathWeight μ ℓ hℓ w y' z ≠ 0) →
      ∀ (y' : Y) (z : Z), (if y' = y then pathWeight μ ℓ hℓ w y' z else 0) = 0 := by
    intro w hw y' z
    by_cases h : y' = y
    · simp only [h, ite_true]
      by_contra hne
      exact hw ⟨y, z, hne⟩
    · simp [h]
  rw [Finset.sum_congr rfl (fun q _ => e q)]
  refine (k6pt_sum_pathX μ hℓ (fun (w : Fin ℓ → X) (y' : Y) (z : Z) =>
    if y' = y then pathWeight μ ℓ hℓ w y' z else 0) hG).trans ?_
  have e2 : ∀ w : Fin ℓ → X, ∑ y', ∑ z, (if y' = y then pathWeight μ ℓ hℓ w y' z else 0) =
      margY μ y * ∑ z, walkYZ μ (List.ofFn w) y z := by
    intro w
    rw [Finset.sum_eq_single y]
    · simp [pathWeight, Finset.mul_sum]
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [e2]
  rw [← Finset.mul_sum, k6pt_row_odd μ hℓ, k6pt_margY_mul_ite]


omit [DecidableEq X] in
private lemma k6pt_walk_cons2 (μ : FinProb (X × Y × Z)) (m : ℕ) (x₁ x₂ : X)
    (w' : Fin (2 * m + 1) → X) (y : Y) (z : Z) :
    walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X)) y z =
      ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * walkYZ μ (List.ofFn w') y' z := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [walkYZ, Matrix.mul_apply]

private lemma k6pt_sum_cons2 (m : ℕ) (F : (Fin (2 * m + 1 + 1 + 1) → X) → ℝ) :
    ∑ w, F w = ∑ x₁, ∑ x₂, ∑ w' : Fin (2 * m + 1) → X, F (Fin.cons x₁ (Fin.cons x₂ w')) := by
  rw [sum_fin_cons]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  exact sum_fin_cons (n := 2 * m + 1) (fun w'' => F (Fin.cons x₁ w''))

/-- row sum of the first two steps followed by an odd walk. -/
private lemma k6pt_row_cons2 (μ : FinProb (X × Y × Z)) (m : ℕ) (x₁ x₂ : X) (y : Y) :
    ∑ w' : Fin (2 * m + 1) → X,
      ∑ z, walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X)) y z =
      ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * (if 0 < margY μ y' then (1 : ℝ) else 0) := by
  simp_rw [k6pt_walk_cons2]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z))]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [sum_walkYZ_row μ m y']

/-- `∑_{x₂, y'} (step a ∘ step x₂)(y,y') [0 < μ_Y(y')] = ∑_z step a (y,z)`. -/
private lemma k6pt_first_letter (μ : FinProb (X × Y × Z)) (a : X) (y : Y) :
    ∑ x₂, ∑ y', (stepYZ μ a * stepZY μ x₂) y y' * (if 0 < margY μ y' then (1 : ℝ) else 0) =
      ∑ z, stepYZ μ a y z := by
  have e : ∀ x₂ : X, ∑ y', (stepYZ μ a * stepZY μ x₂) y y' *
      (if 0 < margY μ y' then (1 : ℝ) else 0) =
      ∑ z', stepYZ μ a y z' *
        ∑ y', stepZY μ x₂ z' y' * (if 0 < margY μ y' then (1 : ℝ) else 0) := by
    intro x₂
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [← Finset.mul_sum, sum_stepZY_mul μ (fun y' => if 0 < margY μ y' then (1 : ℝ) else 0)
    (fun y' h => if_pos h) z']
  by_cases h : 0 < margZ μ z'
  · simp [h]
  · have h0 : margZ μ z' = 0 := le_antisymm (not_lt.mp h) (margZ_nonneg μ z')
    have : stepYZ μ a y z' = 0 := by
      have hp := prob_le_margZ μ a y z'
      rw [h0] at hp
      have : μ.prob (a, y, z') = 0 := le_antisymm hp (μ.nonneg _)
      simp [stepYZ, this]
    simp [h, this]

private lemma k6pt_agg_first (μ : FinProb (X × Y × Z)) (a : X) :
    ∑ y, margY μ y * ∑ z, stepYZ μ a y z = k6ptMargX μ a := by
  rw [k6pt_margX_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => margY_mul_stepYZ μ a y z

/-- `∑_{x₁, y} μ_Y(y) (step x₁ ∘ step a)(y,y') = ∑_z μ(a,y',z)`. -/
private lemma k6pt_agg_two (μ : FinProb (X × Y × Z)) (a : X) (y' : Y) :
    ∑ x₁, ∑ y, margY μ y * (stepYZ μ x₁ * stepZY μ a) y y' = ∑ z, μ.prob (a, y', z) := by
  have h1 : ∀ x₁ y, margY μ y * (stepYZ μ x₁ * stepZY μ a) y y' =
      ∑ z, μ.prob (x₁, y, z) * stepZY μ a z y' := by
    intro x₁ y
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, margY_mul_stepYZ]
  simp_rw [h1]
  calc ∑ x₁, ∑ y, ∑ z, μ.prob (x₁, y, z) * stepZY μ a z y'
      = ∑ x₁, ∑ z, ∑ y, μ.prob (x₁, y, z) * stepZY μ a z y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x₁, ∑ y, μ.prob (x₁, y, z) * stepZY μ a z y' := Finset.sum_comm
    _ = ∑ z, margZ μ z * stepZY μ a z y' := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [margZ_eq_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
    _ = ∑ z, μ.prob (a, y', z) :=
        Finset.sum_congr rfl fun z _ => margZ_mul_stepZY μ a y' z


/-- stationarity of `μ_Y` for the two-step kernel. -/
private lemma k6pt_stat_two (μ : FinProb (X × Y × Z)) (y' : Y) :
    ∑ y, margY μ y * ∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y' = margY μ y' := by
  simp_rw [Finset.mul_sum]
  calc ∑ y, ∑ x₁, ∑ x₂, margY μ y * (stepYZ μ x₁ * stepZY μ x₂) y y'
      = ∑ x₁, ∑ y, ∑ x₂, margY μ y * (stepYZ μ x₁ * stepZY μ x₂) y y' := Finset.sum_comm
    _ = ∑ x₁, ∑ x₂, ∑ y, margY μ y * (stepYZ μ x₁ * stepZY μ x₂) y y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₂, ∑ x₁, ∑ y, margY μ y * (stepYZ μ x₁ * stepZY μ x₂) y y' := Finset.sum_comm
    _ = ∑ x₂, ∑ z, μ.prob (x₂, y', z) :=
        Finset.sum_congr rfl fun x₂ _ => k6pt_agg_two μ x₂ y'
    _ = margY μ y' := (margY_eq_sum μ y').symm

private lemma k6pt_mu_pos_of_ne (μ : FinProb (X × Y × Z)) (a : X) (y : Y) (z : Z)
    (h : μ.prob (a, y, z) ≠ 0) : (if 0 < margY μ y then (1 : ℝ) else 0) = 1 :=
  if_pos (lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg _) (Ne.symm h)) (prob_le_margY μ a y z))

/-- the weighted letter marginal of the walk: letter at position `k` of the `(2m+1)`-step walk
started from `μ_Y` has law `μ_x`. -/
private lemma k6pt_letter_weighted (μ : FinProb (X × Y × Z)) :
    ∀ (m k : ℕ) (hk : k < 2 * m + 1) (a : X),
      ∑ y, margY μ y * ∑ w : Fin (2 * m + 1) → X,
        ∑ z, (if w ⟨k, hk⟩ = a then walkYZ μ (List.ofFn w) y z else 0) = k6ptMargX μ a := by
  intro m
  induction m with
  | zero =>
    intro k hk a
    have hk0 : k = 0 := by omega
    subst hk0
    rw [← k6pt_agg_first μ a]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    change ∑ w : Fin (0 + 1) → X, ∑ z, (if w ⟨0, hk⟩ = a then
      walkYZ μ (List.ofFn w) y z else 0) = _
    rw [sum_fin_cons]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => ?_
      have : (Fin.cons a (default : Fin 0 → X) : Fin (0 + 1) → X) ⟨0, hk⟩ = a := rfl
      simp [List.ofFn_succ, walkYZ]
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => ?_
      have : (Fin.cons b (default : Fin 0 → X) : Fin (0 + 1) → X) ⟨0, hk⟩ = b := rfl
      simp [hb]
    · simp
  | succ m ih =>
    intro k hk a
    change ∑ y, margY μ y * ∑ w : Fin (2 * m + 1 + 1 + 1) → X,
        ∑ z, (if w ⟨k, hk⟩ = a then walkYZ μ (List.ofFn w) y z else 0) = _
    rcases k with _ | _ | k
    · -- letter 0
      have e : ∀ y, ∑ w : Fin (2 * m + 1 + 1 + 1) → X,
          ∑ z, (if w ⟨0, hk⟩ = a then walkYZ μ (List.ofFn w) y z else 0) =
          ∑ z, stepYZ μ a y z := by
        intro y
        rw [k6pt_sum_cons2]
        have e1 : ∀ x₁ x₂ : X, ∑ w' : Fin (2 * m + 1) → X, ∑ z,
            (if (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨0, hk⟩ = a then
              walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') :
                Fin (2 * m + 1 + 1 + 1) → X)) y z else 0) =
            if x₁ = a then ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' *
              (if 0 < margY μ y' then (1 : ℝ) else 0) else 0 := by
          intro x₁ x₂
          by_cases hx : x₁ = a
          · simp only [hx, ite_true]
            have h0' : ∀ w' : Fin (2 * m + 1) → X,
                (Fin.cons a (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨0, hk⟩ = a :=
              fun _ => rfl
            simp only [h0', ite_true]
            exact k6pt_row_cons2 μ m a x₂ y
          · have h0' : ∀ w' : Fin (2 * m + 1) → X,
                (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨0, hk⟩ = x₁ :=
              fun _ => rfl
            simp [hx]
        simp_rw [e1]
        rw [Finset.sum_eq_single a]
        · simp only [ite_true]
          exact k6pt_first_letter μ a y
        · intro b _ hb
          simp [hb]
        · simp
      simp_rw [e]
      exact k6pt_agg_first μ a
    · -- letter 1
      have e : ∀ y, ∑ w : Fin (2 * m + 1 + 1 + 1) → X,
          ∑ z, (if w ⟨0 + 1, hk⟩ = a then walkYZ μ (List.ofFn w) y z else 0) =
          ∑ x₁, ∑ y', (stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0) := by
        intro y
        rw [k6pt_sum_cons2]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have e1 : ∀ x₂ : X, ∑ w' : Fin (2 * m + 1) → X, ∑ z,
            (if (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨0 + 1, hk⟩ = a then
              walkYZ μ (List.ofFn (Fin.cons x₁ (Fin.cons x₂ w') :
                Fin (2 * m + 1 + 1 + 1) → X)) y z else 0) =
            if x₂ = a then ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' *
              (if 0 < margY μ y' then (1 : ℝ) else 0) else 0 := by
          intro x₂
          have h0' : ∀ w' : Fin (2 * m + 1) → X,
              (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨0 + 1, hk⟩ = x₂ :=
            fun _ => rfl
          simp only [h0']
          by_cases hx : x₂ = a
          · simp only [hx, ite_true]
            exact k6pt_row_cons2 μ m x₁ a y
          · simp [hx]
        simp_rw [e1]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      simp_rw [e]
      calc ∑ y, margY μ y * ∑ x₁, ∑ y', (stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0)
          = ∑ y, ∑ x₁, ∑ y', margY μ y * ((stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0)) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ x₁, ∑ y, ∑ y', margY μ y * ((stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0)) := Finset.sum_comm
        _ = ∑ x₁, ∑ y', ∑ y, margY μ y * ((stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y', ∑ x₁, ∑ y, margY μ y * ((stepYZ μ x₁ * stepZY μ a) y y' *
            (if 0 < margY μ y' then (1 : ℝ) else 0)) := Finset.sum_comm
        _ = ∑ y', (∑ z, μ.prob (a, y', z)) * (if 0 < margY μ y' then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [← k6pt_agg_two μ a y', Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ = k6ptMargX μ a := by
            rw [k6pt_margX_eq_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h : μ.prob (a, y', z) = 0
            · simp [h]
            · rw [k6pt_mu_pos_of_ne μ a y' z h, mul_one]
    · -- letter k + 2
      have e : ∀ y, ∑ w : Fin (2 * m + 1 + 1 + 1) → X,
          ∑ z, (if w ⟨k + 1 + 1, hk⟩ = a then walkYZ μ (List.ofFn w) y z else 0) =
          ∑ x₁, ∑ x₂, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' *
            (∑ w' : Fin (2 * m + 1) → X, ∑ z,
              (if w' ⟨k, by omega⟩ = a then walkYZ μ (List.ofFn w') y' z else 0)) := by
        intro y
        rw [k6pt_sum_cons2]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        have h0' : ∀ w' : Fin (2 * m + 1) → X,
            (Fin.cons x₁ (Fin.cons x₂ w') : Fin (2 * m + 1 + 1 + 1) → X) ⟨k + 1 + 1, hk⟩ =
              w' ⟨k, by omega⟩ := fun _ => rfl
        simp only [h0', k6pt_walk_cons2]
        calc ∑ w' : Fin (2 * m + 1) → X, ∑ z, (if w' ⟨k, by omega⟩ = a then
              ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * walkYZ μ (List.ofFn w') y' z else 0)
            = ∑ w' : Fin (2 * m + 1) → X, ∑ z, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' *
              (if w' ⟨k, by omega⟩ = a then walkYZ μ (List.ofFn w') y' z else 0) := by
              refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun z _ => ?_
              split_ifs <;> simp
          _ = ∑ w' : Fin (2 * m + 1) → X, ∑ y', ∑ z, (stepYZ μ x₁ * stepZY μ x₂) y y' *
              (if w' ⟨k, by omega⟩ = a then walkYZ μ (List.ofFn w') y' z else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y', ∑ w' : Fin (2 * m + 1) → X, ∑ z, (stepYZ μ x₁ * stepZY μ x₂) y y' *
              (if w' ⟨k, by omega⟩ = a then walkYZ μ (List.ofFn w') y' z else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w' _ => ?_
              rw [Finset.mul_sum]
      simp_rw [e]
      set S : Y → ℝ := fun y' => ∑ w' : Fin (2 * m + 1) → X, ∑ z,
        (if w' ⟨k, by omega⟩ = a then walkYZ μ (List.ofFn w') y' z else 0) with hS
      have e3 : ∀ y, ∑ x₁, ∑ x₂, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * S y' =
          ∑ y', (∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y') * S y' := by
        intro y
        calc ∑ x₁, ∑ x₂, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * S y'
            = ∑ x₁, ∑ y', ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y' * S y' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y', ∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y' * S y' := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_mul]
      calc ∑ y, margY μ y * ∑ x₁, ∑ x₂, ∑ y', (stepYZ μ x₁ * stepZY μ x₂) y y' * S y'
          = ∑ y, ∑ y', margY μ y * ((∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y') * S y') := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [e3 y, Finset.mul_sum]
        _ = ∑ y', ∑ y, margY μ y * ((∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y') * S y') :=
            Finset.sum_comm
        _ = ∑ y', (∑ y, margY μ y * ∑ x₁, ∑ x₂, (stepYZ μ x₁ * stepZY μ x₂) y y') * S y' := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ = ∑ y', margY μ y' * S y' := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [k6pt_stat_two]
        _ = k6ptMargX μ a := ih k (by omega) a


theorem k6pt_pathTrick_letter_marg (μ : FinProb (X × Y × Z)) (ℓ : ℕ) (hℓ : Odd ℓ) (k : Fin ℓ)
    (a : X) :
    ∑ q ∈ univ.filter (fun q : PathX μ ℓ hℓ × Y × Z => q.1.1 k = a), (pathTrick μ ℓ hℓ).prob q =
      k6ptMargX μ a := by
  obtain ⟨m, hm⟩ := id hℓ
  subst hm
  rw [Finset.sum_filter]
  have e : ∀ q : PathX μ (2 * m + 1) hℓ × Y × Z,
      (if q.1.1 k = a then (pathTrick μ (2 * m + 1) hℓ).prob q else 0) =
        (fun (w : Fin (2 * m + 1) → X) (y' : Y) (z : Z) =>
          if w k = a then pathWeight μ (2 * m + 1) hℓ w y' z else 0) q.1.1 q.2.1 q.2.2 :=
    fun q => rfl
  have hG : ∀ w : Fin (2 * m + 1) → X,
      (¬ ∃ (y' : Y) (z : Z), pathWeight μ (2 * m + 1) hℓ w y' z ≠ 0) →
      ∀ (y' : Y) (z : Z), (if w k = a then pathWeight μ (2 * m + 1) hℓ w y' z else 0) = 0 := by
    intro w hw y' z
    by_cases h : w k = a
    · simp only [h, ite_true]
      by_contra hne
      exact hw ⟨y', z, hne⟩
    · simp [h]
  rw [Finset.sum_congr rfl (fun q _ => e q)]
  refine (k6pt_sum_pathX μ hℓ (fun (w : Fin (2 * m + 1) → X) (y' : Y) (z : Z) =>
    if w k = a then pathWeight μ (2 * m + 1) hℓ w y' z else 0) hG).trans ?_
  calc ∑ w : Fin (2 * m + 1) → X, ∑ y, ∑ z,
        (if w k = a then pathWeight μ (2 * m + 1) hℓ w y z else 0)
      = ∑ y, ∑ w : Fin (2 * m + 1) → X, ∑ z,
        (if w k = a then pathWeight μ (2 * m + 1) hℓ w y z else 0) := Finset.sum_comm
    _ = ∑ y, margY μ y * ∑ w : Fin (2 * m + 1) → X,
        ∑ z, (if w ⟨k.1, k.2⟩ = a then walkYZ μ (List.ofFn w) y z else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [pathWeight]
        split_ifs <;> simp
    _ = k6ptMargX μ a := k6pt_letter_weighted μ m k.1 k.2 a

private lemma k6pt_sum_filter_perm {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (π : FinProb α) (P : β → Prop) [DecidablePred P] [DecidablePred fun p => P (e p)] :
    ∑ q ∈ univ.filter P, (k6ptPerm e π).prob q = ∑ p ∈ univ.filter (fun p => P (e p)), π.prob p := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Equiv.sum_comp e (fun q => if P q then (k6ptPerm e π).prob q else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [k6ptPerm]

theorem k6ptTrickY_marg_x (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) (x : X) :
    ∑ q ∈ univ.filter (fun q : X × K6ptGamPlus μ r hr × Z => q.1 = x), (k6ptTrickY μ r hr).prob q =
      k6ptMargX μ x := by
  unfold k6ptTrickY
  rw [k6pt_sum_filter_perm]
  have h := k6pt_pathTrick_start_marg (k6ptViewY μ) (2 ^ r - 1) (k6pt_odd hr) x
  refine h.trans ?_
  unfold margY k6ptViewY k6ptMargX
  rw [k6pt_sum_filter_perm]
  rfl

theorem k6ptTrickZ_marg_x (μ : FinProb (X × Y × Z)) (r : ℕ) (hr : 1 ≤ r) (x : X) :
    ∑ q ∈ univ.filter (fun q : X × Y × K6ptPhiPlus μ r hr => q.1 = x), (k6ptTrickZ μ r hr).prob q =
      k6ptMargX μ x := by
  unfold k6ptTrickZ
  rw [k6pt_sum_filter_perm]
  have h := k6pt_pathTrick_start_marg (k6ptViewZ μ) (2 ^ r - 1) (k6pt_odd hr) x
  refine h.trans ?_
  unfold margY k6ptViewZ k6ptMargX
  rw [k6pt_sum_filter_perm]
  rfl

theorem k6ptMu2_marg_x (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (x : X) :
    ∑ q ∈ univ.filter (fun q : X × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂ => q.1 = x),
      (k6ptMu2 μ r₁ hr₁ r₂ hr₂).prob q = k6ptMargX μ x :=
  (k6ptTrickZ_marg_x (k6ptMu1 μ r₁ hr₁) r₂ hr₂ x).trans (k6ptTrickY_marg_x μ r₁ hr₁ x)

/-- each of the three letters of `μ⁺` has law `μ_x` (Lemma walk-stationary (b), Lemma chain (e)). -/
theorem k6ptMuPlus_letter_marg (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (k : Fin 3) (a : X) :
    ∑ q ∈ univ.filter (fun q : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂ =>
      q.1.1 k = a), (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob q = k6ptMargX μ a :=
  (k6pt_pathTrick_letter_marg (k6ptMu2 μ r₁ hr₁ r₂ hr₂) 3 k6pt_odd_three k a).trans
    (k6ptMu2_marg_x μ hr₁ hr₂ a)

private lemma k6pt_sum_split {α : Type} [Fintype α] (g h : α → X) (f : α → ℝ) (a : X) :
    ∑ p ∈ univ.filter (fun p => g p = a), f p =
      ∑ b : X, ∑ p ∈ univ.filter (fun p => g p = a ∧ h p = b), f p := by
  rw [← Finset.sum_fiberwise (s := univ.filter (fun p => g p = a)) (g := h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]

/-- Prop. uniform-weight (c): the letters `w₁`, `w₃` of `ν` have law `(μ_x - a₀ U)/(1 - a₀)`. -/
theorem k6pt_nu_letter_law (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (μm ν : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂))
    {a₀ : ℝ}
    (hdec : ∀ p, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p = a₀ * μm.prob p + (1 - a₀) * ν.prob p)
    (hunif : ∀ a b : X, ∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
        K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a ∧ p.1.1 2 = b),
        μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2) (a : X) :
    (1 - a₀) * (∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
        K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a), ν.prob p) =
      k6ptMargX μ a - a₀ / (Fintype.card X : ℝ) ∧
    (1 - a₀) * (∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
        K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 2 = a), ν.prob p) =
      k6ptMargX μ a - a₀ / (Fintype.card X : ℝ) := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by
    have : 0 < Fintype.card X := by
      by_contra h0
      have h0' : Fintype.card X = 0 := by omega
      have hne : IsEmpty X := Fintype.card_eq_zero_iff.1 h0'
      exact hne.false a
    positivity
  have key : ∀ (P : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂ → Prop)
      [DecidablePred P],
      ∑ p ∈ univ.filter P, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p = k6ptMargX μ a →
      ∑ p ∈ univ.filter P, μm.prob p = 1 / (Fintype.card X : ℝ) →
      (1 - a₀) * ∑ p ∈ univ.filter P, ν.prob p = k6ptMargX μ a - a₀ / (Fintype.card X : ℝ) := by
    intro P _ h1 h2
    have h3 : ∑ p ∈ univ.filter P, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p =
        a₀ * ∑ p ∈ univ.filter P, μm.prob p + (1 - a₀) * ∑ p ∈ univ.filter P, ν.prob p := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => hdec p
    rw [h1, h2] at h3
    have : a₀ * (1 / (Fintype.card X : ℝ)) = a₀ / (Fintype.card X : ℝ) := by ring
    linarith
  have hb : ∑ _b : X, 1 / (Fintype.card X : ℝ) ^ 2 = 1 / (Fintype.card X : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨key _ (k6ptMuPlus_letter_marg μ hr₁ hr₂ 0 a) ?_, key _ (k6ptMuPlus_letter_marg μ hr₁ hr₂ 2 a) ?_⟩
  · rw [k6pt_sum_split (fun p => p.1.1 0) (fun p => p.1.1 2) μm.prob a, ← hb]
    exact Finset.sum_congr rfl fun b _ => hunif a b
  · rw [k6pt_sum_split (fun p => p.1.1 2) (fun p => p.1.1 0) μm.prob a, ← hb]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hunif b a]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm

/-- consequently `μ_x ≥ a₀ U` pointwise (so `ν_* ≥ 0`), for `a₀ < 1`. -/
theorem k6pt_margX_ge_of_weight (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂)
    (μm ν : FinProb (K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ × K6ptPhi μ r₁ hr₁ r₂ hr₂))
    {a₀ : ℝ} (ha₁ : a₀ < 1)
    (hdec : ∀ p, (k6ptMuPlus μ r₁ hr₁ r₂ hr₂).prob p = a₀ * μm.prob p + (1 - a₀) * ν.prob p)
    (hunif : ∀ a b : X, ∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
        K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a ∧ p.1.1 2 = b),
        μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2) (a : X) :
    a₀ / (Fintype.card X : ℝ) ≤ k6ptMargX μ a := by
  have h := (k6pt_nu_letter_law μ hr₁ hr₂ μm ν hdec hunif a).1
  have hnn : 0 ≤ (1 - a₀) * ∑ p ∈ univ.filter (fun p : K6ptSig μ r₁ hr₁ r₂ hr₂ × K6ptGam μ r₁ hr₁ ×
      K6ptPhi μ r₁ hr₁ r₂ hr₂ => p.1.1 0 = a), ν.prob p :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => ν.nonneg p)
  linarith

end Stationarity




end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.PathTrickInequality -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Track B: the path-trick inequality (paper IV, Lemma 3.9 `from-mu-to-path`)

Source: arXiv:2307.16248v2 `writeup_stability.tex`, statement L1803-1816, proof L1817-1855.

Reading of the source used here: `μ_{2^t}` is the `x`-path trick of length `ℓ = 2^t - 1` (`t ≥ 1`), the exponent is
the printed `2^t`, the output function is `h'` (`condZ`), `altProd` uses `f` at even `0`-indexed
positions and `conj f` at odd ones, and the tensor carrier is `μ^{⊗ι}` against `(μ_ℓ)^{⊗ι}`.

Proof idea (walk form, no `ν_ℓ`): with `P = ∑ₓ f(x) · stepYZ x`, `P̄ = ∑ₓ conj f(x) · stepZY x` and
`K = P P̄` (a matrix on `Y`, self-adjoint for the `μ_Y`-weighted inner product), the right-hand side
is `⟨conj g, K^{2^{t-1}} conj g⟩`, the identity `Q_1 = ‖h'‖²` is the base step, and the iterated
Cauchy-Schwarz is `‖⟨u, K^N u⟩‖² ≤ ‖⟨u, K^{2N} u⟩‖` for `‖u‖ ≤ 1`.
-/

section

open Finset
open scoped Matrix
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section PathIneq
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- `F(x⃗) = ∏ₖ f(xₖ)` for even `k`, `conj f(xₖ)` for odd `k` (`k` is `0`-indexed; for `ℓ = 2^t - 1`
this is the source's `f(x_ℓ) ∏_{j<2^{t-1}} f(x_{2j-1}) conj f(x_{2j})`). -/
def altProd {W : Type} (f : W → ℂ) {ℓ : ℕ} (w : Fin ℓ → W) : ℂ :=
  ∏ k : Fin ℓ, if k.val % 2 = 0 then f (w k) else star (f (w k))

/-- `h'(z) = 𝔼_{(x',y',z')∼μ}[conj f(x') conj g(y') | z' = z]`. -/
def condZ (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) (z : Z) : ℂ :=
  ∑ p : X × Y, ((μ.prob (p.1, p.2, z) / margZ μ z : ℝ) : ℂ) * (star (f p.1) * star (g p.2))

/-- the same for the product distribution `μ^{⊗ι}` (conditioning on the whole `z`-vector). -/
def condZPi (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (z : ι → Z) : ℂ :=
  ∑ p : ι → X × Y, ((∏ i, μ.prob ((p i).1, (p i).2, z i) / margZ μ (z i) : ℝ) : ℂ) *
    (star (f fun i => (p i).1) * star (g fun i => (p i).2))

/- ### Weighted inner products -/

/-- weighted sesquilinear form -/
private def ip {α : Type} [Fintype α] (w : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * (star (a i) * b i)

private lemma ip_star {α : Type} [Fintype α] (w : α → ℝ) (a b : α → ℂ) :
    star (ip w a b) = ip w b a := by
  unfold ip
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma ip_self {α : Type} [Fintype α] (w : α → ℝ) (a : α → ℂ) :
    ip w a a = ((∑ i, w i * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (a i) * a i = ((‖a i‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' _
  rw [this]

private lemma norm_ip_le {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : α → ℂ) :
    ‖ip w a b‖ ^ 2 ≤ (∑ i, w i * ‖a i‖ ^ 2) * (∑ i, w i * ‖b i‖ ^ 2) := by
  have h1 : ‖ip w a b‖ ≤ ∑ i, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (hw i)]
    rw [show Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) =
      (Real.sqrt (w i) * Real.sqrt (w i)) * (‖a i‖ * ‖b i‖) by ring, Real.mul_self_sqrt (hw i)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i) * ‖a i‖)
    (fun i => Real.sqrt (w i) * ‖b i‖)
  have e1 : ∀ i, (Real.sqrt (w i) * ‖a i‖) ^ 2 = w i * ‖a i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e2 : ∀ i, (Real.sqrt (w i) * ‖b i‖) ^ 2 = w i * ‖b i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2] at h2
  calc ‖ip w a b‖ ^ 2 ≤ (∑ i, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private lemma map_mul_ofReal {A B C : Type} [Fintype B] (M : Matrix A B ℝ) (N : Matrix B C ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/- ### Complex step matrices and the closed form of the alternating walk sum -/

private def S1 (μ : FinProb (X × Y × Z)) (x : X) : Matrix Y Z ℂ :=
  (stepYZ μ x).map Complex.ofReal

private def S2 (μ : FinProb (X × Y × Z)) (x : X) : Matrix Z Y ℂ :=
  (stepZY μ x).map Complex.ofReal

/-- `P = ∑ₓ f(x) · stepYZ x` -/
private def Pm (μ : FinProb (X × Y × Z)) (f : X → ℂ) : Matrix Y Z ℂ := ∑ x, f x • S1 μ x

/-- `P̄ = ∑ₓ conj f(x) · stepZY x` -/
private def Pbm (μ : FinProb (X × Y × Z)) (f : X → ℂ) : Matrix Z Y ℂ :=
  ∑ x, star (f x) • S2 μ x

/-- the alternating walk sum of length `2m+1` -/
private def Tm (μ : FinProb (X × Y × Z)) (f : X → ℂ) (m : ℕ) : Matrix Y Z ℂ :=
  ∑ w : Fin (2 * m + 1) → X, altProd f w • (walkYZ μ (List.ofFn w)).map Complex.ofReal

private lemma sum_fin_cons_gen {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → X) → M) :
    ∑ w, F w = ∑ x, ∑ w' : Fin n → X, F (Fin.cons x w') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) (fun p => F (Fin.cons p.1 p.2)) F
    (fun p => rfl)).symm

private lemma sum_fin_cons_cons {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : (Fin (n + 1 + 1) → X) → M) :
    ∑ w, F w = ∑ x₁, ∑ x₂, ∑ w' : Fin n → X, F (Fin.cons x₁ (Fin.cons x₂ w')) := by
  rw [sum_fin_cons_gen]
  exact Finset.sum_congr rfl fun x₁ _ => sum_fin_cons_gen (fun w => F (Fin.cons x₁ w))

private lemma altProd_cons_cons {W : Type} (f : W → ℂ) {n : ℕ} (x₁ x₂ : W) (w : Fin n → W) :
    altProd f (Fin.cons x₁ (Fin.cons x₂ w : Fin (n + 1) → W) : Fin (n + 1 + 1) → W) =
      f x₁ * star (f x₂) * altProd f w := by
  simp only [altProd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ]
  have h : ∀ i : Fin n, (i.val + 1 + 1) % 2 = i.val % 2 := fun i => by omega
  simp only [h]
  simp [mul_assoc]

private lemma altProd_one {W : Type} (f : W → ℂ) (w : Fin 1 → W) : altProd f w = f (w 0) := by
  simp [altProd]

private lemma Tm_zero (μ : FinProb (X × Y × Z)) (f : X → ℂ) : Tm μ f 0 = Pm μ f := by
  unfold Tm Pm S1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun w => ?_)
  simp [altProd_one, List.ofFn_succ, walkYZ]

private lemma triple_sum {W : Type} [Fintype W] (a : X → Matrix Y Z ℂ) (b : X → Matrix Z Y ℂ)
    (c : W → Matrix Y Z ℂ) :
    (∑ x, a x) * (∑ x, b x) * (∑ w, c w) = ∑ x₁, ∑ x₂, ∑ w, a x₁ * b x₂ * c w := by
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have e1 : a x₁ * ∑ x, b x = ∑ x₂, a x₁ * b x₂ := Matrix.mul_sum _ _ _
  rw [e1, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  exact Matrix.mul_sum _ _ _

private lemma Tm_succ (μ : FinProb (X × Y × Z)) (f : X → ℂ) (m : ℕ) :
    Tm μ f (m + 1) = Pm μ f * Pbm μ f * Tm μ f m := by
  unfold Tm
  change ∑ w : Fin (2 * m + 1 + 1 + 1) → X,
    altProd f w • (walkYZ μ (List.ofFn w)).map Complex.ofReal = _
  rw [sum_fin_cons_cons]
  unfold Pm Pbm
  rw [triple_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [altProd_cons_cons, List.ofFn_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, walkYZ, map_mul_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc, S1, S2]
  congr 1
  ring

private lemma Tm_eq (μ : FinProb (X × Y × Z)) (f : X → ℂ) (m : ℕ) :
    Tm μ f m = (Pm μ f * Pbm μ f) ^ m * Pm μ f := by
  induction m with
  | zero => simp [Tm_zero]
  | succ m ih =>
    rw [Tm_succ, ih, pow_succ']
    simp only [Matrix.mul_assoc]

private lemma Pm_apply (μ : FinProb (X × Y × Z)) (f : X → ℂ) (y : Y) (z : Z) :
    Pm μ f y z = ∑ x, f x * ((stepYZ μ x y z : ℝ) : ℂ) := by
  simp [Pm, S1, Matrix.sum_apply]

private lemma Pbm_apply (μ : FinProb (X × Y × Z)) (f : X → ℂ) (z : Z) (y : Y) :
    Pbm μ f z y = ∑ x, star (f x) * ((stepZY μ x z y : ℝ) : ℂ) := by
  simp [Pbm, S2, Matrix.sum_apply]

private lemma margY_Pm (μ : FinProb (X × Y × Z)) (f : X → ℂ) (y : Y) (z : Z) :
    (margY μ y : ℂ) * Pm μ f y z = (margZ μ z : ℂ) * star (Pbm μ f z y) := by
  rw [Pm_apply, Pbm_apply, star_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have c1 : (margY μ y : ℂ) * (stepYZ μ x y z : ℂ) = (μ.prob (x, y, z) : ℂ) := by
    exact_mod_cast margY_mul_stepYZ μ x y z
  have c2 : (margZ μ z : ℂ) * (stepZY μ x z y : ℂ) = (μ.prob (x, y, z) : ℂ) := by
    exact_mod_cast margZ_mul_stepZY μ x y z
  simp only [star_mul', star_star, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination f x * c1 - f x * c2

/-- `K = P P̄`, the `Y → Y` transition operator of the alternating walk (two steps) -/
private lemma margY_K (μ : FinProb (X × Y × Z)) (f : X → ℂ) (y y' : Y) :
    (margY μ y : ℂ) * (Pm μ f * Pbm μ f) y y' =
      ∑ z, (margZ μ z : ℂ) * (star (Pbm μ f z y) * Pbm μ f z y') := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, margY_Pm]
  ring

private lemma mulVec_apply' {A B : Type} [Fintype B] (M : Matrix A B ℂ) (v : B → ℂ) (i : A) :
    (M *ᵥ v) i = ∑ j, M i j * v j := rfl

private lemma ip_K (μ : FinProb (X × Y × Z)) (f : X → ℂ) (u v : Y → ℂ) :
    ip (margY μ) u ((Pm μ f * Pbm μ f) *ᵥ v) = ip (margZ μ) (Pbm μ f *ᵥ u) (Pbm μ f *ᵥ v) := by
  unfold ip
  simp only [mulVec_apply']
  have hz : ∀ z, (margZ μ z : ℂ) * (star (∑ y, Pbm μ f z y * u y) * ∑ y', Pbm μ f z y' * v y') =
      ∑ y, ∑ y', (margZ μ z : ℂ) * (star (Pbm μ f z y * u y) * (Pbm μ f z y' * v y')) :=
    fun z => by
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
  have hy : ∀ y, (margY μ y : ℂ) * (star (u y) * ∑ y', (Pm μ f * Pbm μ f) y y' * v y') =
      ∑ y', ∑ z, (margZ μ z : ℂ) * (star (Pbm μ f z y * u y) * (Pbm μ f z y' * v y')) :=
    fun y => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have := margY_K μ f y y'
      calc (margY μ y : ℂ) * (star (u y) * ((Pm μ f * Pbm μ f) y y' * v y'))
          = star (u y) * v y' * ((margY μ y : ℂ) * (Pm μ f * Pbm μ f) y y') := by ring
        _ = star (u y) * v y' *
            ∑ z, (margZ μ z : ℂ) * (star (Pbm μ f z y) * Pbm μ f z y') := by rw [this]
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [star_mul']
          ring
  simp only [hz, hy]
  exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm

private lemma ip_pow_selfadj {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) (K : Matrix α α ℂ)
    (hK : ∀ u v, ip w u (K *ᵥ v) = ip w (K *ᵥ u) v) :
    ∀ (n : ℕ) (u v : α → ℂ), ip w u ((K ^ n) *ᵥ v) = ip w ((K ^ n) *ᵥ u) v := by
  intro n
  induction n with
  | zero => intro u v; simp
  | succ n ih =>
    intro u v
    calc ip w u ((K ^ (n + 1)) *ᵥ v) = ip w u ((K ^ n) *ᵥ (K *ᵥ v)) := by
          rw [pow_succ, Matrix.mulVec_mulVec]
      _ = ip w ((K ^ n) *ᵥ u) (K *ᵥ v) := ih _ _
      _ = ip w (K *ᵥ ((K ^ n) *ᵥ u)) v := hK _ _
      _ = ip w ((K ^ (n + 1)) *ᵥ u) v := by rw [Matrix.mulVec_mulVec, pow_succ']

private lemma iter_cs {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) (K : Matrix α α ℂ)
    (hK : ∀ u v, ip w u (K *ᵥ v) = ip w (K *ᵥ u) v) (u : α → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∀ k : ℕ, ‖ip w u (K *ᵥ u)‖ ^ (2 ^ k) ≤ ‖ip w u ((K ^ (2 ^ k)) *ᵥ u)‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    set N := 2 ^ k with hN
    set v := (K ^ N) *ᵥ u with hv
    have hcs := norm_ip_le w hw u v
    have hu2 : ∑ i, w i * ‖u i‖ ^ 2 ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hw1
      have h0 := norm_nonneg (u i)
      calc w i * ‖u i‖ ^ 2 ≤ w i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h0 (hu i)) (hw i)
        _ = w i := mul_one _
    have hvv : ∑ i, w i * ‖v i‖ ^ 2 = ‖ip w v v‖ := by
      rw [ip_self, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have hvv2 : ip w v v = ip w u ((K ^ (2 ^ (k + 1))) *ᵥ u) := by
      rw [hv, ← ip_pow_selfadj w K hK N u, Matrix.mulVec_mulVec, ← pow_add, pow_succ, mul_two]
    have hstep : ‖ip w u v‖ ^ 2 ≤ ‖ip w u ((K ^ (2 ^ (k + 1))) *ᵥ u)‖ := by
      calc ‖ip w u v‖ ^ 2 ≤ (∑ i, w i * ‖u i‖ ^ 2) * (∑ i, w i * ‖v i‖ ^ 2) := hcs
        _ ≤ 1 * (∑ i, w i * ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hu2
            (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
        _ = _ := by rw [one_mul, hvv, hvv2]
    calc ‖ip w u (K *ᵥ u)‖ ^ (2 ^ (k + 1)) = (‖ip w u (K *ᵥ u)‖ ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
      _ ≤ ‖ip w u v‖ ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ _ := hstep

/- ### The base step -/

private lemma sum_triple_z {M : Type*} [AddCommMonoid M] (F : X × Y × Z → M) :
    ∑ p, F p = ∑ z, ∑ q : X × Y, F (q.1, q.2, z) := by
  simp only [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

private lemma sum_margZ (μ : FinProb (X × Y × Z)) : ∑ z, margZ μ z = 1 := by
  rw [← μ.sum_eq_one, sum_triple_z (M := ℝ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [margZ_eq_sum, Fintype.sum_prod_type]

private lemma sum_xy_eq (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) (z : Z) :
    ∑ p : X × Y, (μ.prob (p.1, p.2, z) : ℂ) * (f p.1 * g p.2) =
      (margZ μ z : ℂ) * star (condZ μ f g z) := by
  unfold condZ
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have c2 : (margZ μ z : ℂ) * ((μ.prob (p.1, p.2, z) / margZ μ z : ℝ) : ℂ) =
      (μ.prob (p.1, p.2, z) : ℂ) := by
    have := margZ_mul_stepZY μ p.1 p.2 z
    simp only [stepZY, Matrix.of_apply] at this
    exact_mod_cast this
  simp only [star_mul', star_star, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination (f p.1 * g p.2) * (-c2)

private lemma A_eq_ip (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) (h : Z → ℂ) :
    ∑ p : X × Y × Z, (μ.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2) =
      ip (margZ μ) (condZ μ f g) h := by
  rw [sum_triple_z]
  unfold ip
  refine Finset.sum_congr rfl fun z _ => ?_
  have := sum_xy_eq μ f g z
  calc ∑ q : X × Y, (μ.prob (q.1, q.2, z) : ℂ) * (f q.1 * g q.2 * h z)
      = (∑ q : X × Y, (μ.prob (q.1, q.2, z) : ℂ) * (f q.1 * g q.2)) * h z := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = _ := by rw [this]; ring

/-- Paper IV `lem:from-mu-to-path`, the base Cauchy-Schwarz step (`#base-cauchy-schwarz`). -/
theorem from_mu_to_path_base (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    (∑ p : X × Y × Z, (μ.prob p : ℂ) * (f p.1 * g p.2.1 * condZ μ f g p.2.2) =
        ((∑ z, margZ μ z * ‖condZ μ f g z‖ ^ 2 : ℝ) : ℂ)) ∧
      ‖∑ p : X × Y × Z, (μ.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ 2 ≤
        ∑ z, margZ μ z * ‖condZ μ f g z‖ ^ 2 := by
  have hw : ∀ z, 0 ≤ margZ μ z := margZ_nonneg μ
  refine ⟨?_, ?_⟩
  · rw [A_eq_ip, ip_self]
  · rw [A_eq_ip]
    refine (norm_ip_le (margZ μ) hw _ _).trans ?_
    have h1 : ∑ z, margZ μ z * ‖h z‖ ^ 2 ≤ 1 := by
      rw [← sum_margZ μ]
      refine Finset.sum_le_sum fun z _ => ?_
      have h0 := norm_nonneg (h z)
      calc margZ μ z * ‖h z‖ ^ 2 ≤ margZ μ z * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h0 (hh z)) (hw z)
        _ = margZ μ z := mul_one _
    have h2 : 0 ≤ ∑ z, margZ μ z * ‖condZ μ f g z‖ ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (sq_nonneg _)
    nlinarith

/- ### The single-copy inequality -/

private lemma sum_pathX (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (G : (Fin ℓ → X) → Y → Z → ℂ) :
    ∑ q : PathX μ ℓ hℓ × Y × Z,
        (pathWeight μ ℓ hℓ q.1.1 q.2.1 q.2.2 : ℂ) * G q.1.1 q.2.1 q.2.2 =
      ∑ r : (Fin ℓ → X) × Y × Z, (pathWeight μ ℓ hℓ r.1 r.2.1 r.2.2 : ℂ) * G r.1 r.2.1 r.2.2 := by
  refine Fintype.sum_of_injective (fun q : PathX μ ℓ hℓ × Y × Z => (q.1.1, q.2)) ?_ _ _ ?_ ?_
  rotate_left 2
  · intro q; rfl
  rotate_right 2
  · rintro ⟨⟨w, hw⟩, y, z⟩ ⟨⟨w', hw'⟩, y', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · intro r hr
    have : pathWeight μ ℓ hℓ r.1 r.2.1 r.2.2 = 0 := by
      by_contra hne
      exact hr ⟨(⟨r.1, r.2.1, r.2.2, hne⟩, r.2.1, r.2.2), rfl⟩
    simp [this]

private lemma Tm_apply (μ : FinProb (X × Y × Z)) (f : X → ℂ) (m : ℕ) (y : Y) (z : Z) :
    Tm μ f m y z = ∑ w : Fin (2 * m + 1) → X,
      altProd f w * ((walkYZ μ (List.ofFn w) y z : ℝ) : ℂ) := by
  simp [Tm, Matrix.sum_apply]

private lemma Pbm_mulVec (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) :
    Pbm μ f *ᵥ (fun y => star (g y)) = condZ μ f g := by
  funext z
  rw [mulVec_apply']
  unfold condZ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pbm_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [stepZY, Matrix.of_apply]
  ring

private lemma B_eq_ip (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ) (m : ℕ)
    (hℓ : Odd (2 * m + 1)) :
    ∑ q : PathX μ (2 * m + 1) hℓ × Y × Z, ((pathTrick μ (2 * m + 1) hℓ).prob q : ℂ) *
        (altProd f q.1.1 * g q.2.1 * condZ μ f g q.2.2) =
      ip (margY μ) (fun y => star (g y))
        (((Pm μ f * Pbm μ f) ^ (m + 1)) *ᵥ (fun y => star (g y))) := by
  have hT : (Tm μ f m) *ᵥ condZ μ f g =
      ((Pm μ f * Pbm μ f) ^ (m + 1)) *ᵥ (fun y => star (g y)) := by
    rw [← Pbm_mulVec μ f g, Tm_eq, Matrix.mulVec_mulVec, pow_succ, Matrix.mul_assoc]
  rw [← hT]
  calc ∑ q : PathX μ (2 * m + 1) hℓ × Y × Z, ((pathTrick μ (2 * m + 1) hℓ).prob q : ℂ) *
        (altProd f q.1.1 * g q.2.1 * condZ μ f g q.2.2)
      = ∑ r : (Fin (2 * m + 1) → X) × Y × Z,
          (pathWeight μ (2 * m + 1) hℓ r.1 r.2.1 r.2.2 : ℂ) *
            (altProd f r.1 * g r.2.1 * condZ μ f g r.2.2) :=
        sum_pathX μ hℓ (fun w y z => altProd f w * g y * condZ μ f g z)
    _ = ∑ y, ∑ z, ∑ w : Fin (2 * m + 1) → X,
          (pathWeight μ (2 * m + 1) hℓ w y z : ℂ) * (altProd f w * g y * condZ μ f g z) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ z, (margY μ y : ℂ) * g y * (Tm μ f m y z * condZ μ f g z) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Tm_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold pathWeight
        push_cast
        ring
    _ = _ := by
        unfold ip
        simp only [mulVec_apply', star_star]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

/-- Paper IV `lem:from-mu-to-path` (Lemma 3.9), one copy of `μ`, `ℓ = 2^t - 1`. The exponent `2^t` is
the printed one; it needs identity (a) of the iterated Cauchy-Schwarz step
(`#iterated-cauchy-schwarz`). -/
theorem from_mu_to_path (μ : FinProb (X × Y × Z)) {t ℓ : ℕ} (hℓ : Odd ℓ) (hℓt : ℓ = 2 ^ t - 1)
    (f : X → ℂ) (g : Y → ℂ) (h : Z → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖∑ p : X × Y × Z, (μ.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ (2 ^ t) ≤
      ‖∑ q : PathX μ ℓ hℓ × Y × Z, ((pathTrick μ ℓ hℓ).prob q : ℂ) *
        (altProd f q.1.1 * g q.2.1 * condZ μ f g q.2.2)‖ := by
  obtain ⟨m, hm⟩ := id hℓ
  subst hm
  have hw : ∀ y, 0 ≤ margY μ y := margY_nonneg μ
  have hw1 : ∑ y, margY μ y ≤ 1 := (sum_margY μ).le
  have hK : ∀ u v : Y → ℂ, ip (margY μ) u ((Pm μ f * Pbm μ f) *ᵥ v) =
      ip (margY μ) ((Pm μ f * Pbm μ f) *ᵥ u) v := by
    intro u v
    calc ip (margY μ) u ((Pm μ f * Pbm μ f) *ᵥ v)
        = ip (margZ μ) (Pbm μ f *ᵥ u) (Pbm μ f *ᵥ v) := ip_K μ f u v
      _ = star (ip (margZ μ) (Pbm μ f *ᵥ v) (Pbm μ f *ᵥ u)) := (ip_star _ _ _).symm
      _ = star (ip (margY μ) v ((Pm μ f * Pbm μ f) *ᵥ u)) := by rw [ip_K]
      _ = _ := ip_star _ _ _
  have hu : ∀ y, ‖(fun y => star (g y)) y‖ ≤ 1 := fun y => by
    simpa using hg y
  have hbase := (from_mu_to_path_base μ f g h hf hg hh).2
  have ha0 : ‖ip (margY μ) (fun y => star (g y)) ((Pm μ f * Pbm μ f) *ᵥ (fun y => star (g y)))‖ =
      ∑ z, margZ μ z * ‖condZ μ f g z‖ ^ 2 := by
    rw [ip_K, Pbm_mulVec, ip_self, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (margZ_nonneg μ z) (sq_nonneg _)
  rw [B_eq_ip]
  cases t with
  | zero => simp at hℓt
  | succ s =>
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    have h3 : 0 < 2 ^ s := by positivity
    have hm1 : m + 1 = 2 ^ s := by omega
    rw [hm1]
    have hit := iter_cs (margY μ) hw hw1 (Pm μ f * Pbm μ f) hK (fun y => star (g y)) hu s
    refine le_trans ?_ hit
    rw [ha0, pow_succ', pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _

/- ### One-boundedness of the building blocks (public: used by the consumers of Lemma 3.9) -/

/-- `‖altProd f w‖ ≤ 1` for a `1`-bounded `f`. -/
theorem norm_altProd_le_one {W : Type} (f : W → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) {ℓ : ℕ}
    (w : Fin ℓ → W) : ‖altProd f w‖ ≤ 1 := by
  unfold altProd
  rw [norm_prod]
  refine Finset.prod_le_one (fun k _ => norm_nonneg _) fun k _ => ?_
  split_ifs
  · exact hf _
  · simpa using hf _

private lemma sum_cond_le_one (μ : FinProb (X × Y × Z)) (z : Z) :
    ∑ p : X × Y, μ.prob (p.1, p.2, z) / margZ μ z ≤ 1 := by
  rw [← Finset.sum_div]
  have : ∑ p : X × Y, μ.prob (p.1, p.2, z) = margZ μ z := by
    rw [margZ_eq_sum, Fintype.sum_prod_type]
  rw [this]
  by_cases hz : margZ μ z = 0
  · simp [hz]
  · rw [div_self hz]

private lemma cond_nonneg (μ : FinProb (X × Y × Z)) (p : X × Y) (z : Z) :
    0 ≤ μ.prob (p.1, p.2, z) / margZ μ z :=
  div_nonneg (μ.nonneg _) (margZ_nonneg μ z)

/-- `‖condZ μ f g z‖ ≤ 1` for `1`-bounded `f, g` (a conditional average of `1`-bounded products). -/
theorem norm_condZ_le_one (μ : FinProb (X × Y × Z)) (f : X → ℂ) (g : Y → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (z : Z) : ‖condZ μ f g z‖ ≤ 1 := by
  unfold condZ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans (sum_cond_le_one μ z))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cond_nonneg μ p z), norm_mul, norm_star,
    norm_star]
  have h1 := hf p.1
  have h2 := hg p.2
  have h3 : ‖f p.1‖ * ‖g p.2‖ ≤ 1 := by
    calc ‖f p.1‖ * ‖g p.2‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc μ.prob (p.1, p.2, z) / margZ μ z * (‖f p.1‖ * ‖g p.2‖)
      ≤ μ.prob (p.1, p.2, z) / margZ μ z * 1 :=
        mul_le_mul_of_nonneg_left h3 (cond_nonneg μ p z)
    _ = _ := mul_one _

/-- `‖condZPi μ ι f g z‖ ≤ 1` for `1`-bounded `f, g` on the product alphabets. -/
theorem norm_condZPi_le_one (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (z : ι → Z) : ‖condZPi μ ι f g z‖ ≤ 1 := by
  unfold condZPi
  have hprod : ∑ p : ι → X × Y, ∏ i, μ.prob ((p i).1, (p i).2, z i) / margZ μ (z i) ≤ 1 := by
    rw [← Fintype.prod_sum (fun i (a : X × Y) => μ.prob (a.1, a.2, z i) / margZ μ (z i))]
    exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg fun p _ => cond_nonneg μ p (z i))
      fun i _ => sum_cond_le_one μ (z i)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans hprod)
  have hnn : 0 ≤ ∏ i, μ.prob ((p i).1, (p i).2, z i) / margZ μ (z i) :=
    Finset.prod_nonneg fun i _ => cond_nonneg μ (p i) (z i)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_mul, norm_star, norm_star]
  have h3 : ‖f fun i => (p i).1‖ * ‖g fun i => (p i).2‖ ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc (∏ i, μ.prob ((p i).1, (p i).2, z i) / margZ μ (z i)) *
        (‖f fun i => (p i).1‖ * ‖g fun i => (p i).2‖)
      ≤ (∏ i, μ.prob ((p i).1, (p i).2, z i) / margZ μ (z i)) * 1 :=
        mul_le_mul_of_nonneg_left h3 hnn
    _ = _ := mul_one _

/- ### The tensor form: `μ^{⊗ι}` as a measure on the product alphabets -/

private lemma sum_pi_two {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (F : ι → A → B → ℝ) :
    ∑ a : ι → A, ∑ b : ι → B, ∏ i, F i (a i) (b i) = ∏ i, ∑ a, ∑ b, F i a b := by
  rw [Fintype.prod_sum (fun i a => ∑ b, F i a b)]
  exact Finset.sum_congr rfl fun a _ => (Fintype.prod_sum (fun i b => F i (a i) b)).symm

/-- the identification `(ι → X × Y × Z) ≃ (ι → X) × (ι → Y) × (ι → Z)` -/
private def tensorEquiv (ι : Type) : (ι → X × Y × Z) ≃ (ι → X) × (ι → Y) × (ι → Z) where
  toFun q := (fun i => (q i).1, fun i => (q i).2.1, fun i => (q i).2.2)
  invFun r := fun i => (r.1 i, r.2.1 i, r.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `μ^{⊗ι}` as a measure on the product alphabets `(ι → X) × (ι → Y) × (ι → Z)` -/
private def tensorProb (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι] :
    FinProb ((ι → X) × (ι → Y) × (ι → Z)) where
  prob r := ∏ i, μ.prob (r.1 i, r.2.1 i, r.2.2 i)
  nonneg r := Finset.prod_nonneg fun i _ => μ.nonneg _
  sum_eq_one := by
    rw [← (μ.pi ι).sum_eq_one]
    exact Fintype.sum_equiv (tensorEquiv ι).symm _ _ (fun r => rfl)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma margY_tensor (μ : FinProb (X × Y × Z)) (y : ι → Y) :
    margY (tensorProb μ ι) y = ∏ i, margY μ (y i) := by
  rw [margY_eq_sum]
  simp_rw [margY_eq_sum]
  exact sum_pi_two (fun i x z => μ.prob (x, y i, z))

private lemma margZ_tensor (μ : FinProb (X × Y × Z)) (z : ι → Z) :
    margZ (tensorProb μ ι) z = ∏ i, margZ μ (z i) := by
  rw [margZ_eq_sum]
  simp_rw [margZ_eq_sum]
  exact sum_pi_two (fun i x y => μ.prob (x, y, z i))

private lemma stepYZ_tensor (μ : FinProb (X × Y × Z)) (x : ι → X) (y : ι → Y) (z : ι → Z) :
    stepYZ (tensorProb μ ι) x y z = ∏ i, stepYZ μ (x i) (y i) (z i) := by
  simp only [stepYZ, Matrix.of_apply]
  rw [margY_tensor]
  exact (Finset.prod_div_distrib _ _).symm

private lemma stepZY_tensor (μ : FinProb (X × Y × Z)) (x : ι → X) (z : ι → Z) (y : ι → Y) :
    stepZY (tensorProb μ ι) x z y = ∏ i, stepZY μ (x i) (z i) (y i) := by
  simp only [stepZY, Matrix.of_apply]
  rw [margZ_tensor]
  exact (Finset.prod_div_distrib _ _).symm

private lemma walkYZ_tensor (μ : FinProb (X × Y × Z)) :
    ∀ (m : ℕ) (L : List (ι → X)), L.length = 2 * m + 1 → ∀ (y : ι → Y) (z : ι → Z),
      walkYZ (tensorProb μ ι) L y z = ∏ i, walkYZ μ (L.map fun x => x i) (y i) (z i) := by
  intro m
  induction m with
  | zero =>
    intro L hL y z
    rcases L with _ | ⟨x, _ | ⟨x₂, rest⟩⟩
    · simp at hL
    · simp [walkYZ, stepYZ_tensor]
    · simp at hL
  | succ m ih =>
    intro L hL y z
    rcases L with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
    · simp at hL
    · simp at hL
    · have hl : rest.length = 2 * m + 1 := by simp at hL; omega
      have e : ∀ y' : ι → Y, walkYZ (tensorProb μ ι) rest y' z =
          ∏ i, walkYZ μ (rest.map fun x => x i) (y' i) (z i) := fun y' => ih rest hl y' z
      rw [walkYZ, Matrix.mul_apply]
      simp only [List.map_cons, walkYZ, Matrix.mul_apply]
      calc ∑ y', (∑ z', stepYZ (tensorProb μ ι) x₁ y z' * stepZY (tensorProb μ ι) x₂ z' y') *
            walkYZ (tensorProb μ ι) rest y' z
          = ∑ y' : ι → Y, ∑ z' : ι → Z, ∏ i, (stepYZ μ (x₁ i) (y i) (z' i) *
              stepZY μ (x₂ i) (z' i) (y' i) * walkYZ μ (rest.map fun x => x i) (y' i) (z i)) := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [e, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z' _ => ?_
            rw [stepYZ_tensor, stepZY_tensor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = ∏ i, ∑ y', ∑ z', (stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y' *
              walkYZ μ (rest.map fun x => x i) y' (z i)) :=
            sum_pi_two (fun i y' z' => stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y' *
              walkYZ μ (rest.map fun x => x i) y' (z i))
        _ = _ := by
            refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.sum_mul]

private lemma pathWeight_tensor (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (W : Fin ℓ → ι → X) (y : ι → Y) (z : ι → Z) :
    pathWeight (tensorProb μ ι) ℓ hℓ W y z =
      ∏ i, pathWeight μ ℓ hℓ (fun k => W k i) (y i) (z i) := by
  obtain ⟨m, hm⟩ := hℓ
  unfold pathWeight
  rw [margY_tensor, walkYZ_tensor μ m _ (by simp [hm]), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.map_ofFn]
  rfl

private lemma condZ_tensor (μ : FinProb (X × Y × Z)) (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (z : ι → Z) : condZ (tensorProb μ ι) f g z = condZPi μ ι f g z := by
  unfold condZ condZPi
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)) _ _ (fun p => ?_)).symm
  rw [margZ_tensor, Finset.prod_div_distrib]
  rfl

private lemma lhs_tensor (μ : FinProb (X × Y × Z)) (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (h : (ι → Z) → ℂ) :
    (μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2)) =
      ∑ r : (ι → X) × (ι → Y) × (ι → Z), ((tensorProb μ ι).prob r : ℂ) *
        (f r.1 * g r.2.1 * h r.2.2) :=
  Fintype.sum_equiv (tensorEquiv ι) _ _ (fun q => rfl)

private lemma rhs_tensor (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) :
    ∑ q : PathX (tensorProb μ ι) ℓ hℓ × (ι → Y) × (ι → Z),
        ((pathTrick (tensorProb μ ι) ℓ hℓ).prob q : ℂ) *
          (altProd f q.1.1 * g q.2.1 * condZ (tensorProb μ ι) f g q.2.2) =
      ((pathTrick μ ℓ hℓ).pi ι).cexpect (fun q =>
        altProd f (fun k i => (q i).1.1 k) * g (fun i => (q i).2.1) *
          condZPi μ ι f g (fun i => (q i).2.2)) := by
  rw [show (∑ q : PathX (tensorProb μ ι) ℓ hℓ × (ι → Y) × (ι → Z),
        ((pathTrick (tensorProb μ ι) ℓ hℓ).prob q : ℂ) *
          (altProd f q.1.1 * g q.2.1 * condZ (tensorProb μ ι) f g q.2.2)) =
      ∑ r : (Fin ℓ → ι → X) × (ι → Y) × (ι → Z),
        (pathWeight (tensorProb μ ι) ℓ hℓ r.1 r.2.1 r.2.2 : ℂ) *
          (altProd f r.1 * g r.2.1 * condZ (tensorProb μ ι) f g r.2.2) from
    sum_pathX (tensorProb μ ι) hℓ (fun w y z => altProd f w * g y * condZ (tensorProb μ ι) f g z)]
  unfold FinProb.cexpect
  symm
  refine Fintype.sum_of_injective
    (fun q : ι → PathX μ ℓ hℓ × Y × Z =>
      ((fun k i => (q i).1.1 k, fun i => (q i).2.1, fun i => (q i).2.2) :
        (Fin ℓ → ι → X) × (ι → Y) × (ι → Z))) ?_ _ _ ?_ ?_
  rotate_left 2
  · intro q
    simp only
    rw [pathWeight_tensor, condZ_tensor]
    rfl
  · intro q q' hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    funext i
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (congrFun h2 i) (congrFun h3 i))
    funext k
    exact congrFun (congrFun h1 k) i
  · intro r hr
    have : pathWeight (tensorProb μ ι) ℓ hℓ r.1 r.2.1 r.2.2 = 0 := by
      rw [pathWeight_tensor]
      by_contra hne
      have hne' : ∀ i, pathWeight μ ℓ hℓ (fun k => r.1 k i) (r.2.1 i) (r.2.2 i) ≠ 0 :=
        fun i => Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
      exact hr ⟨fun i => (⟨fun k => r.1 k i, r.2.1 i, r.2.2 i, hne' i⟩, r.2.1 i, r.2.2 i), rfl⟩
    simp [this]

/-- Paper IV `lem:from-mu-to-path` with the tensor-power carrier (`#tensorization`, intended reading:
`μ^{⊗ι}` on the left and `(μ_ℓ)^{⊗ι}` on the right, the `ℓ` labels of coordinate `i` being the
word `(q i).1.1`). -/
theorem from_mu_to_path_tensor (μ : FinProb (X × Y × Z)) {t ℓ : ℕ} (hℓ : Odd ℓ)
    (hℓt : ℓ = 2 ^ t - 1) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ (2 ^ t) ≤
      ‖((pathTrick μ ℓ hℓ).pi ι).cexpect (fun q =>
        altProd f (fun k i => (q i).1.1 k) * g (fun i => (q i).2.1) *
          condZPi μ ι f g (fun i => (q i).2.2))‖ := by
  rw [lhs_tensor, ← rhs_tensor]
  exact from_mu_to_path (tensorProb μ ι) hℓ hℓt f g h hf hg hh

end PathIneq

end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.K6PathTrickCore -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Track B: the CSP_6 path trick for one measure

Source: CSP_6, l. 699-723 (`lemma:pathtrick`,
`lemma:pathtrick#h-tilde-reduction`, `eq:biginduct`).

For ONE measure `ν` on `A × B × C` (roles: labels `A`, start `B`, end `C`) this file proves

* `k6pt_hTilde_core`: the `h̃`-reduction (`h̃` is `1`-bounded, `𝔼 f g h̃ = ‖h̃‖₂²`,
  `|𝔼 f g h|² ≤ ‖h̃‖₂²`);
* the Markov gluing `k6pt_evenExpect_double` (the step of CSP_6 `eq:biginduct` that the source leaves implicit):
  `Q_{N+N} = ∑_y margY(y) |R_N(y)|²`, with base case `Q₂ = 𝔼 f g h̃` (`k6pt_evenExpect_two`);
* `k6pt_biginduct_core` (`eq:biginduct`): `|𝔼 f g h|^{2^r} ≤ |Q_{2^r}|`;
* `k6pt_pathtrick_core` (`lemma:pathtrick`), which is `from_mu_to_path`.

`k6ptAlt` and `k6ptCondC` are definitionally `altProd` and `condZ`.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section K6ptCore
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- `F(w) = ∏ₖ f(wₖ)` for even `k`, `conj f(wₖ)` for odd `k` (`k` is `0`-indexed). For `ℓ = 2^r - 1`
this is the source's `f⁺(x) = ∏_{i=1}^{2^{r-1}} f(xᵢ) ∏_{i=1}^{2^{r-1}-1} conj f(xᵢ')` on the labels
`(x₁, x₁', …, x_{2^{r-1}})`. -/
def k6ptAlt {W : Type} (f : W → ℂ) {ℓ : ℕ} (w : Fin ℓ → W) : ℂ :=
  ∏ k : Fin ℓ, if k.val % 2 = 0 then f (w k) else star (f (w k))

/-- `f⁺` is `1`-bounded when `f` is. -/
theorem norm_k6ptAlt_le_one {W : Type} (f : W → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) {ℓ : ℕ}
    (w : Fin ℓ → W) : ‖k6ptAlt f w‖ ≤ 1 := by
  unfold k6ptAlt
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
  split_ifs
  · exact hf _
  · simpa using hf _

/-- `h̃(c) = 𝔼_{(a,b,c')∼ν}[conj(f(a) g(b)) | c' = c]` (K6 `#h-tilde-reduction`); with Lean's
`x / 0 = 0` it is `0` where `ν_C(c) = 0`. -/
def k6ptCondC (ν : FinProb (A × B × C)) (f : A → ℂ) (g : B → ℂ) (c : C) : ℂ :=
  ∑ p : A × B, ((ν.prob (p.1, p.2, c) / margZ ν c : ℝ) : ℂ) * (star (f p.1) * star (g p.2))

/-- The left side of CSP_6 `eq:biginduct` for one measure `ν` on `A × B × C`: the expectation over the
`N`-step walk `y₁ → y_{N/2+1}` of the alternating product of `f` along its `N` labels times
`g(y₁) conj g(y_end)`; weights `margY ν y₁ · walkYY ν labels y₁ y_end` (`N` even). -/
def k6ptEvenExpect (ν : FinProb (A × B × C)) (N : ℕ) (f : A → ℂ) (g : B → ℂ) : ℂ :=
  ∑ w : Fin N → A, ∑ y : B, ∑ y' : B,
    ((margY ν y * walkYY ν (List.ofFn w) y y' : ℝ) : ℂ) * (k6ptAlt f w * (g y * star (g y')))

/-- `R_N(y) = ∑_{v, y'} walk_N(v)(y, y') · F(v) · conj g(y')`: the contribution of a walk of `N`
steps started at `y` (used in the Markov gluing). -/
def k6ptEvenR (ν : FinProb (A × B × C)) (N : ℕ) (f : A → ℂ) (g : B → ℂ) (y : B) : ℂ :=
  ∑ v : Fin N → A, ∑ y' : B,
    ((walkYY ν (List.ofFn v) y y' : ℝ) : ℂ) * (k6ptAlt f v * star (g y'))

/- ### Private helpers -/

/-- weighted sesquilinear form -/
private def ipk {α : Type} [Fintype α] (w : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * (star (a i) * b i)

private lemma ipk_self {α : Type} [Fintype α] (w : α → ℝ) (a : α → ℂ) :
    ipk w a a = ((∑ i, w i * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  unfold ipk
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (a i) * a i = ((‖a i‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' _
  rw [this]

private lemma norm_ipk_le {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a b : α → ℂ) :
    ‖ipk w a b‖ ^ 2 ≤ (∑ i, w i * ‖a i‖ ^ 2) * (∑ i, w i * ‖b i‖ ^ 2) := by
  have h1 : ‖ipk w a b‖ ≤ ∑ i, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (hw i)]
    rw [show Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖) =
      (Real.sqrt (w i) * Real.sqrt (w i)) * (‖a i‖ * ‖b i‖) by ring, Real.mul_self_sqrt (hw i)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i) * ‖a i‖)
    (fun i => Real.sqrt (w i) * ‖b i‖)
  have e1 : ∀ i, (Real.sqrt (w i) * ‖a i‖) ^ 2 = w i * ‖a i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e2 : ∀ i, (Real.sqrt (w i) * ‖b i‖) ^ 2 = w i * ‖b i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2] at h2
  calc ‖ipk w a b‖ ^ 2 ≤ (∑ i, Real.sqrt (w i) * ‖a i‖ * (Real.sqrt (w i) * ‖b i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private lemma sum_xy_eq_k6 (ν : FinProb (A × B × C)) (f : A → ℂ) (g : B → ℂ) (c : C) :
    ∑ p : A × B, (ν.prob (p.1, p.2, c) : ℂ) * (f p.1 * g p.2) =
      (margZ ν c : ℂ) * star (k6ptCondC ν f g c) := by
  unfold k6ptCondC
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have c2 : (margZ ν c : ℂ) * ((ν.prob (p.1, p.2, c) / margZ ν c : ℝ) : ℂ) =
      (ν.prob (p.1, p.2, c) : ℂ) := by
    have := margZ_mul_stepZY ν p.1 p.2 c
    simp only [stepZY, Matrix.of_apply] at this
    exact_mod_cast this
  simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination (f p.1 * g p.2) * (-c2)

private lemma sum_reorder5 {M : Type} [AddCommMonoid M] (T : A → A → B → B → C → M) :
    ∑ a₁, ∑ a₂, ∑ y, ∑ y', ∑ c, T a₁ a₂ y y' c =
      ∑ c, ∑ a₁, ∑ a₂, ∑ y, ∑ y', T a₁ a₂ y y' c := by
  calc ∑ a₁, ∑ a₂, ∑ y, ∑ y', ∑ c, T a₁ a₂ y y' c
      = ∑ a₁, ∑ a₂, ∑ y, ∑ c, ∑ y', T a₁ a₂ y y' c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₁, ∑ a₂, ∑ c, ∑ y, ∑ y', T a₁ a₂ y y' c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₁, ∑ c, ∑ a₂, ∑ y, ∑ y', T a₁ a₂ y y' c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma sum_reorder5b {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] {M : Type} [AddCommMonoid M] (T : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e = ∑ e, ∑ a, ∑ c, ∑ b, ∑ d, T a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, T a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, T a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, T a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, T a b c d e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma k6ptAlt_append {m n : ℕ} (hm : Even m) (f : A → ℂ) (u : Fin m → A)
    (v : Fin n → A) : k6ptAlt f (Fin.append u v) = k6ptAlt f u * k6ptAlt f v := by
  obtain ⟨k, hk⟩ := hm
  unfold k6ptAlt
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : (m + i.val) % 2 = i.val % 2 := by omega
    simp [Fin.append_right, this]

private lemma k6ptAlt_rev {N : ℕ} (hN : Even N) (f : A → ℂ) (u : Fin N → A) :
    k6ptAlt f (u ∘ Fin.rev) = star (k6ptAlt f u) := by
  obtain ⟨k, hk⟩ := hN
  unfold k6ptAlt
  rw [star_prod]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  have h1 : (Fin.revPerm i).val = N - (i.val + 1) := by simp [Fin.revPerm, Fin.val_rev]
  simp only [Function.comp, Fin.revPerm_apply]
  by_cases hi : (Fin.rev i).val % 2 = 0
  · have : ¬ (i.val % 2 = 0) := by
      have := Fin.val_rev i
      omega
    have hi' : (N - (i.val + 1)) % 2 = 0 := by rw [← Fin.val_rev]; exact hi
    simp [this, hi']
  · have : i.val % 2 = 0 := by
      have := Fin.val_rev i
      omega
    have hi' : ¬ (N - (i.val + 1)) % 2 = 0 := by rw [← Fin.val_rev]; exact hi
    simp [this, hi']

private lemma ofFn_rev_k6 {N : ℕ} (u : Fin N → A) :
    (List.ofFn u).reverse = List.ofFn (u ∘ Fin.rev) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp]
  congr 1
  ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

private def revEquivK6 (N : ℕ) : (Fin N → A) ≃ (Fin N → A) where
  toFun u := u ∘ Fin.rev
  invFun u := u ∘ Fin.rev
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

private lemma sum_four_mul {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (L : α → β → ℂ) (Rr : γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, L a b * Rr c d = (∑ a, ∑ b, L a b) * ∑ c, ∑ d, Rr c d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-- the left factor of the gluing: `∑_{u,y} margY(y) walk_u(y,m) F(u) g(y) = margY(m) conj R_N(m)`. -/
private lemma k6pt_gluing_left (ν : FinProb (A × B × C)) {N : ℕ} (hN : Even N) (f : A → ℂ)
    (g : B → ℂ) (m : B) :
    ∑ u : Fin N → A, ∑ y, ((margY ν y * walkYY ν (List.ofFn u) y m : ℝ) : ℂ) *
        (k6ptAlt f u * g y) =
      (margY ν m : ℂ) * star (k6ptEvenR ν N f g m) := by
  have h1 : ∀ u : Fin N → A, ∑ y, ((margY ν y * walkYY ν (List.ofFn u) y m : ℝ) : ℂ) *
        (k6ptAlt f u * g y) =
      ∑ y, ((margY ν m * walkYY ν (List.ofFn (u ∘ Fin.rev)) m y : ℝ) : ℂ) *
        (star (k6ptAlt f (u ∘ Fin.rev)) * g y) := by
    intro u
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [walkYY_reverse ν (List.ofFn u) (by simpa using hN) y m, ofFn_rev_k6, k6ptAlt_rev hN,
      star_star]
  rw [Finset.sum_congr rfl fun u _ => h1 u]
  refine (Fintype.sum_equiv (revEquivK6 N) _
    (fun u => ∑ y, ((margY ν m * walkYY ν (List.ofFn u) m y : ℝ) : ℂ) *
        (star (k6ptAlt f u) * g y)) (fun u => rfl)).trans ?_
  unfold k6ptEvenR
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  ring

private lemma sum_reorder5c {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] {M : Type} [AddCommMonoid M] (T : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e = ∑ b, ∑ c, ∑ e, ∑ a, ∑ d, T a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e
      = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, T a b c d e := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, T a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ e, ∑ d, T a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma k6ptCondC_sum (ν : FinProb (A × B × C)) (f : A → ℂ) (g : B → ℂ) (c : C) :
    k6ptCondC ν f g c =
      ∑ a, ∑ y', ((stepZY ν a c y' : ℝ) : ℂ) * (star (f a) * star (g y')) := by
  unfold k6ptCondC
  rw [Fintype.sum_prod_type]
  rfl

private lemma walkYY_snoc_k6 (ν : FinProb (A × B × C)) (a : A) :
    ∀ (k : ℕ) (w : List A), w.length = 2 * k + 1 →
      walkYY ν (w ++ [a]) = walkYZ ν w * stepZY ν a := by
  intro k
  induction k with
  | zero =>
    intro w hw
    match w, hw with
    | [x], _ => simp [walkYY, walkYZ]
  | succ k ih =>
    intro w hw
    match w, hw with
    | x₁ :: x₂ :: rest, hw =>
      have hr : rest.length = 2 * k + 1 := by simp at hw; omega
      have := ih rest hr
      simp only [List.cons_append, walkYY, walkYZ]
      rw [this]
      simp only [Matrix.mul_assoc]

private lemma sum_pathX_k6 (ν : FinProb (A × B × C)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (G : (Fin ℓ → A) → B → C → ℂ) :
    ∑ q : PathX ν ℓ hℓ × B × C,
        (pathWeight ν ℓ hℓ q.1.1 q.2.1 q.2.2 : ℂ) * G q.1.1 q.2.1 q.2.2 =
      ∑ r : (Fin ℓ → A) × B × C, (pathWeight ν ℓ hℓ r.1 r.2.1 r.2.2 : ℂ) * G r.1 r.2.1 r.2.2 := by
  refine Fintype.sum_of_injective (fun q : PathX ν ℓ hℓ × B × C => (q.1.1, q.2)) ?_ _ _ ?_ ?_
  rotate_left 2
  · intro q; rfl
  rotate_right 2
  · rintro ⟨⟨w, hw⟩, y, z⟩ ⟨⟨w', hw'⟩, y', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · intro r hr
    have : pathWeight ν ℓ hℓ r.1 r.2.1 r.2.2 = 0 := by
      by_contra hne
      exact hr ⟨(⟨r.1, r.2.1, r.2.2, hne⟩, r.2.1, r.2.2), rfl⟩
    simp [this]

/-- K6 `#h-tilde-reduction`, one measure: (1) `h̃` is `1`-bounded, (2) `𝔼[f g h̃] = ‖h̃‖₂²`, (3)
`|𝔼 f g h|² ≤ ‖h̃‖₂²` (Cauchy-Schwarz, `‖h‖ ≤ 1`). -/
theorem k6pt_hTilde_core (ν : FinProb (A × B × C)) (f : A → ℂ) (g : B → ℂ) (h : C → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1) (hh : ∀ c, ‖h c‖ ≤ 1) :
    (∀ c, ‖k6ptCondC ν f g c‖ ≤ 1) ∧
    (∑ p : A × B × C, (ν.prob p : ℂ) * (f p.1 * g p.2.1 * k6ptCondC ν f g p.2.2) =
      ((∑ c, margZ ν c * ‖k6ptCondC ν f g c‖ ^ 2 : ℝ) : ℂ)) ∧
    ‖∑ p : A × B × C, (ν.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ 2 ≤
      ∑ c, margZ ν c * ‖k6ptCondC ν f g c‖ ^ 2 := by
  have hb := from_mu_to_path_base ν f g h hf hg hh
  exact ⟨fun c => norm_condZ_le_one ν f g hf hg c, hb.1, hb.2⟩

/-- regrouping: `Q_N = ∑_y margY(y) g(y) R_N(y)` (no parity needed). -/
theorem k6pt_evenExpect_eq (ν : FinProb (A × B × C)) (N : ℕ) (f : A → ℂ) (g : B → ℂ) :
    k6ptEvenExpect ν N f g = ∑ y, (margY ν y : ℂ) * (g y * k6ptEvenR ν N f g y) := by
  unfold k6ptEvenExpect k6ptEvenR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y' _ => ?_
  push_cast
  ring

/-- base case (identity (a)): `Q_2 = 𝔼[f g h̃] = ∑_c ν_C(c) ‖h̃(c)‖²`. -/
theorem k6pt_evenExpect_two (ν : FinProb (A × B × C)) (f : A → ℂ) (g : B → ℂ) :
    k6ptEvenExpect ν 2 f g = ((∑ c, margZ ν c * ‖k6ptCondC ν f g c‖ ^ 2 : ℝ) : ℂ) := by
  have e1 : k6ptEvenExpect ν 2 f g = ∑ a₁, ∑ a₂, ∑ y, ∑ y', ∑ c,
      ((ν.prob (a₁, y, c) : ℝ) : ℂ) * (f a₁ * g y) *
        (((stepZY ν a₂ c y' : ℝ) : ℂ) * (star (f a₂) * star (g y'))) := by
    unfold k6ptEvenExpect
    refine (Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => A) _
      (fun p : A × A => ∑ y, ∑ y', ∑ c, ((ν.prob (p.1, y, c) : ℝ) : ℂ) * (f p.1 * g y) *
        (((stepZY ν p.2 c y' : ℝ) : ℂ) * (star (f p.2) * star (g y')))) (fun w => ?_)).trans
      (Fintype.sum_prod_type _) |>.trans ?_
    · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      simp only [piFinTwoEquiv_apply, List.ofFn_succ, List.ofFn_zero, walkYY, k6ptAlt,
        Fin.prod_univ_two, Fin.succ_zero_eq_one]
      simp only [Matrix.mul_one]
      simp only [Matrix.mul_apply, Fin.val_zero, Fin.val_one, Nat.zero_mod, if_true,
        Nat.one_mod, one_ne_zero, if_false]
      simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← margY_mul_stepYZ ν (w 0) y c]
      push_cast
      ring
    · rfl
  have e2 : ∀ c, ((margZ ν c * ‖k6ptCondC ν f g c‖ ^ 2 : ℝ) : ℂ) =
      (∑ a₁, ∑ y, ((ν.prob (a₁, y, c) : ℝ) : ℂ) * (f a₁ * g y)) *
        (∑ a₂, ∑ y', ((stepZY ν a₂ c y' : ℝ) : ℂ) * (star (f a₂) * star (g y'))) := by
    intro c
    have hh : k6ptCondC ν f g c =
        ∑ a₂, ∑ y', ((stepZY ν a₂ c y' : ℝ) : ℂ) * (star (f a₂) * star (g y')) := by
      unfold k6ptCondC
      rw [Fintype.sum_prod_type]
      rfl
    have hs := sum_xy_eq_k6 ν f g c
    rw [Fintype.sum_prod_type] at hs
    rw [hs, ← hh]
    have hc : star (k6ptCondC ν f g c) * k6ptCondC ν f g c = ((‖k6ptCondC ν f g c‖ : ℝ) : ℂ) ^ 2 :=
      Complex.conj_mul' _
    push_cast
    rw [← hc]
    ring
  rw [e1, Complex.ofReal_sum]
  simp only [e2, Finset.sum_mul_sum]
  exact sum_reorder5 (fun a₁ a₂ y y' c => ((ν.prob (a₁, y, c) : ℝ) : ℂ) * (f a₁ * g y) *
        (((stepZY ν a₂ c y' : ℝ) : ℂ) * (star (f a₂) * star (g y'))))

/-- THE MARKOV GLUING: the walk of `N + N` steps is a walk of `N` steps glued to an
independent walk of `N` steps (`walkYY_append`), and the first half is the reversal of a walk
started at the gluing vertex (`walkYY_reverse`); since `N` is even the alternating product of the
reversed word is the complex conjugate (`F(rev u) = conj F(u)`), hence `Q_{N+N} = ∑_y margY(y)
|R_N(y)|²`, a nonnegative real. -/
theorem k6pt_evenExpect_double (ν : FinProb (A × B × C)) {N : ℕ} (hN : Even N) (f : A → ℂ)
    (g : B → ℂ) :
    k6ptEvenExpect ν (N + N) f g = ((∑ y, margY ν y * ‖k6ptEvenR ν N f g y‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ (u v : Fin N → A) (y y' : B),
      ((margY ν y * walkYY ν (List.ofFn (Fin.append u v)) y y' : ℝ) : ℂ) *
        (k6ptAlt f (Fin.append u v) * (g y * star (g y'))) =
      ∑ m, (((margY ν y * walkYY ν (List.ofFn u) y m : ℝ) : ℂ) * (k6ptAlt f u * g y)) *
        (((walkYY ν (List.ofFn v) m y' : ℝ) : ℂ) * (k6ptAlt f v * star (g y'))) := by
    intro u v y y'
    rw [List.ofFn_fin_append, walkYY_append ν _ _ (by simpa using hN) (by simpa using hN),
      k6ptAlt_append hN, Matrix.mul_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  unfold k6ptEvenExpect
  rw [← (Fin.appendEquiv N N).sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => hterm u v y y').trans ?_
  rw [sum_reorder5b]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine (sum_four_mul (fun (u : Fin N → A) (y : B) =>
      ((margY ν y * walkYY ν (List.ofFn u) y m : ℝ) : ℂ) * (k6ptAlt f u * g y))
    (fun (v : Fin N → A) (y' : B) =>
      ((walkYY ν (List.ofFn v) m y' : ℝ) : ℂ) * (k6ptAlt f v * star (g y')))).trans ?_
  rw [k6pt_gluing_left ν hN f g m]
  have hc : star (k6ptEvenR ν N f g m) * k6ptEvenR ν N f g m =
      ((‖k6ptEvenR ν N f g m‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' _
  push_cast
  rw [mul_assoc]
  exact congrArg _ hc

/-- the Cauchy-Schwarz step `|Q_N|² ≤ Q_{N+N}`. -/
theorem k6pt_evenExpect_sq_le (ν : FinProb (A × B × C)) {N : ℕ} (hN : Even N) (f : A → ℂ)
    (g : B → ℂ) (hg : ∀ b, ‖g b‖ ≤ 1) :
    ‖k6ptEvenExpect ν N f g‖ ^ 2 ≤ ‖k6ptEvenExpect ν (N + N) f g‖ := by
  have hQ : k6ptEvenExpect ν N f g =
      ipk (margY ν) (fun y => star (g y)) (k6ptEvenR ν N f g) := by
    rw [k6pt_evenExpect_eq]
    unfold ipk
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_star]
  have hw : ∀ y, 0 ≤ margY ν y := margY_nonneg ν
  have hcs := norm_ipk_le (margY ν) hw (fun y => star (g y)) (k6ptEvenR ν N f g)
  have hg2 : ∑ y, margY ν y * ‖star (g y)‖ ^ 2 ≤ 1 := by
    rw [← sum_margY ν]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 := norm_nonneg (g y)
    rw [norm_star]
    calc margY ν y * ‖g y‖ ^ 2 ≤ margY ν y * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h0 (hg y)) (hw y)
      _ = margY ν y := mul_one _
  have hR0 : 0 ≤ ∑ y, margY ν y * ‖k6ptEvenR ν N f g y‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  rw [k6pt_evenExpect_double ν hN f g, Complex.norm_real, Real.norm_of_nonneg hR0, hQ]
  calc _ ≤ _ := hcs
    _ ≤ 1 * (∑ y, margY ν y * ‖k6ptEvenR ν N f g y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hg2 hR0
    _ = _ := one_mul _

/-- the `(ℓ+1)`-step walk is the `ℓ`-step path trick with the last label and endpoint averaged into
`h̃`: `walkYY (w ++ [a]) = walkYZ w * stepZY a`, `F(w ++ [a]) = F(w) conj f(a)` for `ℓ` odd. -/
theorem k6pt_evenExpect_eq_pathTrick (ν : FinProb (A × B × C)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (f : A → ℂ) (g : B → ℂ) :
    k6ptEvenExpect ν (ℓ + 1) f g =
      ∑ q : PathX ν ℓ hℓ × B × C, ((pathTrick ν ℓ hℓ).prob q : ℂ) *
        (k6ptAlt f q.1.1 * g q.2.1 * k6ptCondC ν f g q.2.2) := by
  obtain ⟨m, hm⟩ := id hℓ
  have hterm : ∀ (a : A) (w : Fin ℓ → A) (y y' : B),
      ((margY ν y * walkYY ν (List.ofFn (Fin.snoc (α := fun _ => A) w a : Fin (ℓ + 1) → A))
          y y' : ℝ) : ℂ) *
        (k6ptAlt f (Fin.snoc (α := fun _ => A) w a : Fin (ℓ + 1) → A) * (g y * star (g y'))) =
      ∑ z, ((margY ν y * walkYZ ν (List.ofFn w) y z : ℝ) : ℂ) *
        (k6ptAlt f w * g y * (((stepZY ν a z y' : ℝ) : ℂ) * (star (f a) * star (g y')))) := by
    intro a w y y'
    have hl : List.ofFn (Fin.snoc (α := fun _ => A) w a : Fin (ℓ + 1) → A) =
        List.ofFn w ++ [a] := by
      rw [List.ofFn_succ']
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have ha : k6ptAlt f (Fin.snoc (α := fun _ => A) w a : Fin (ℓ + 1) → A) =
        k6ptAlt f w * star (f a) := by
      unfold k6ptAlt
      rw [Fin.prod_univ_castSucc]
      have h1 : ¬ ((Fin.last ℓ).val % 2 = 0) := by
        rw [Fin.val_last]
        omega
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, h1, if_false]
    rw [hl, ha, walkYY_snoc_k6 ν a m _ (by simp [hm]), Matrix.mul_apply, Finset.mul_sum,
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast
    ring
  unfold k6ptEvenExpect
  rw [← (Fin.snocEquiv fun _ : Fin (ℓ + 1) => A).sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => hterm a w y y').trans ?_
  rw [sum_reorder5c]
  refine Eq.trans ?_ (sum_pathX_k6 ν hℓ
    (fun w y z => k6ptAlt f w * g y * k6ptCondC ν f g z)).symm
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [k6ptCondC_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rfl

/-- CSP_6 `eq:biginduct` for one measure: `|𝔼 f g h|^{2^r} ≤ |Q_{2^r}|`. -/
theorem k6pt_biginduct_core (ν : FinProb (A × B × C)) {r : ℕ} (hr : 1 ≤ r) (f : A → ℂ)
    (g : B → ℂ) (h : C → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1)
    (hh : ∀ c, ‖h c‖ ≤ 1) :
    ‖∑ p : A × B × C, (ν.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ (2 ^ r) ≤
      ‖k6ptEvenExpect ν (2 ^ r) f g‖ := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h3 := (k6pt_hTilde_core ν f g h hf hg hh).2.2
    have h0 : 0 ≤ ∑ c, margZ ν c * ‖k6ptCondC ν f g c‖ ^ 2 :=
      Finset.sum_nonneg fun c _ => mul_nonneg (margZ_nonneg ν c) (sq_nonneg _)
    rw [pow_one, k6pt_evenExpect_two, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h3
  | succ r hr ih =>
    have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).2 even_two
    have h2 := k6pt_evenExpect_sq_le ν hev f g hg
    have e : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [e]
    calc _ = (‖∑ p : A × B × C, (ν.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ (2 ^ r)) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ ‖k6ptEvenExpect ν (2 ^ r) f g‖ ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ _ := h2

/-- CSP_6 `lemma:pathtrick` for one measure, `ℓ = 2^r - 1`. -/
theorem k6pt_pathtrick_core (ν : FinProb (A × B × C)) {r ℓ : ℕ} (hℓ : Odd ℓ)
    (hℓt : ℓ = 2 ^ r - 1) (f : A → ℂ) (g : B → ℂ) (h : C → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1) (hh : ∀ c, ‖h c‖ ≤ 1) :
    ‖∑ p : A × B × C, (ν.prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2)‖ ^ (2 ^ r) ≤
      ‖∑ q : PathX ν ℓ hℓ × B × C, ((pathTrick ν ℓ hℓ).prob q : ℂ) *
        (k6ptAlt f q.1.1 * g q.2.1 * k6ptCondC ν f g q.2.2)‖ :=
  from_mu_to_path ν hℓ hℓt f g h hf hg hh

end K6ptCore
end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.K6PathTrickIneq -/
/-
# Track B: the `n`-fold path-trick statements (tensorization)

Source: CSP_6, l. 699-740 (`lemma:pathtrick#h-tilde-reduction`,
`eq:biginduct`, `lemma:pathtrick`, `eq:3path`) for `μ^{⊗ι}`.

`k6ptReg μ ι` regroups the product measure on `(ι → X) × (ι → Y) × (ι → Z)`; the tensorization of
`margY`, `margZ`, `walkYZ`, `walkYY`, `pathWeight` and the path-trick expectation are proved here
(the private lemmas of `PathTrickInequality` are the model). The `n`-fold statements then follow
from the one-measure statements of `K6PathTrickCore`, applied to `k6ptReg μ ι`. `k6pt_pathtrick` uses
`from_mu_to_path_tensor`. `k6pt_eq3path` has no connectivity hypothesis (the correlation bound is the
composition of three trick inequalities). The `_eps` forms add `0 ≤ ε` as typing.
-/

section


open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

/- ### Regrouping `μ^{⊗ι}` as a distribution on `Σ^ι × Γ^ι × Φ^ι` -/
section K6ptTensor
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- `(ι → X × Y × Z) ≃ (ι → X) × (ι → Y) × (ι → Z)`. -/
def k6ptEqReg (X Y Z ι : Type) : (ι → X × Y × Z) ≃ (ι → X) × (ι → Y) × (ι → Z) where
  toFun p := (fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2)
  invFun q := fun i => (q.1 i, q.2.1 i, q.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `μ^{⊗ι}` as a distribution on `(ι → X) × (ι → Y) × (ι → Z)`: weight `∏ᵢ μ(xᵢ, yᵢ, zᵢ)`. -/
def k6ptReg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι] :
    FinProb ((ι → X) × (ι → Y) × (ι → Z)) :=
  k6ptPerm (k6ptEqReg X Y Z ι) (μ.pi ι)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem k6ptReg_prob (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → Y) (z : ι → Z) :
    (k6ptReg μ ι).prob (x, y, z) = ∏ i, μ.prob (x i, y i, z i) := rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem k6pt_cexpect_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : (ι → X) → (ι → Y) → (ι → Z) → ℂ) :
    (μ.pi ι).cexpect (fun p => G (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2)) =
      (k6ptReg μ ι).cexpect (fun q => G q.1 q.2.1 q.2.2) :=
  (k6pt_cexpect_perm (k6ptEqReg X Y Z ι) (μ.pi ι) (fun q => G q.1 q.2.1 q.2.2)).symm

/-- `h̃(z) = 𝔼_{(x,y,z')∼μ^{⊗ι}}[conj(f(x) g(y)) | z' = z]` (K6 `#h-tilde-reduction`): the
conditional expectation under the product measure. -/
def k6ptHTilde (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) : (ι → Z) → ℂ :=
  k6ptCondC (k6ptReg μ ι) f g

/-- the left side of CSP_6 `eq:biginduct` for `n = |ι|` coordinates: the walk is run independently in
each coordinate; weight `∏ᵢ margY(yᵢ) · walkYY(labelsᵢ)(yᵢ, y'ᵢ)`, labels `(x₁, x₁', …)` collected
as the vectors `k ↦ (xₖ(i))ᵢ` (`N` even). -/
def k6ptWalkPi (μ : FinProb (X × Y × Z)) (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) : ℂ :=
  ∑ p : ι → (Fin N → X) × Y × Y,
    ((∏ i, (margY μ (p i).2.1 * walkYY μ (List.ofFn (p i).1) (p i).2.1 (p i).2.2) : ℝ) : ℂ) *
      (k6ptAlt f (fun k i => (p i).1 k) *
        (g (fun i => (p i).2.1) * star (g (fun i => (p i).2.2))))

/- Tensorization of the walk (the product measure's walk is the product of the walks). -/

private lemma k6pt_sum_pi_two {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (F : ι → A → B → ℝ) :
    ∑ a : ι → A, ∑ b : ι → B, ∏ i, F i (a i) (b i) = ∏ i, ∑ a, ∑ b, F i a b := by
  rw [Fintype.prod_sum (fun i a => ∑ b, F i a b)]
  exact Finset.sum_congr rfl fun a _ => (Fintype.prod_sum (fun i b => F i (a i) b)).symm

theorem k6pt_margY_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (y : ι → Y) : margY (k6ptReg μ ι) y = ∏ i, margY μ (y i) := by
  rw [margY_eq_sum]
  simp_rw [margY_eq_sum]
  exact k6pt_sum_pi_two (fun i x z => μ.prob (x, y i, z))

theorem k6pt_margZ_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (z : ι → Z) : margZ (k6ptReg μ ι) z = ∏ i, margZ μ (z i) := by
  rw [margZ_eq_sum]
  simp_rw [margZ_eq_sum]
  exact k6pt_sum_pi_two (fun i x y => μ.prob (x, y, z i))

private lemma k6pt_stepYZ_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → Y) (z : ι → Z) :
    stepYZ (k6ptReg μ ι) x y z = ∏ i, stepYZ μ (x i) (y i) (z i) := by
  simp only [stepYZ, Matrix.of_apply]
  rw [k6pt_margY_reg, k6ptReg_prob]
  exact (Finset.prod_div_distrib _ _).symm

private lemma k6pt_stepZY_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : ι → Z) (y : ι → Y) :
    stepZY (k6ptReg μ ι) x z y = ∏ i, stepZY μ (x i) (z i) (y i) := by
  simp only [stepZY, Matrix.of_apply]
  rw [k6pt_margZ_reg, k6ptReg_prob]
  exact (Finset.prod_div_distrib _ _).symm

theorem k6pt_walkYZ_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (xs : List (ι → X)) (hxs : Odd xs.length) (y : ι → Y) (z : ι → Z) :
    walkYZ (k6ptReg μ ι) xs y z = ∏ i, walkYZ μ (xs.map fun x => x i) (y i) (z i) := by
  obtain ⟨m, hm⟩ := hxs
  have hm' : xs.length = 2 * m + 1 := by omega
  clear hm
  induction m generalizing xs y z with
  | zero =>
    rcases xs with _ | ⟨x, _ | ⟨x₂, rest⟩⟩
    · simp at hm'
    · simp [walkYZ, k6pt_stepYZ_reg]
    · simp at hm'
  | succ m ih =>
    rcases xs with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
    · simp at hm'
    · simp only [List.length_singleton] at hm'
      omega
    · have hl : rest.length = 2 * m + 1 := by simp at hm'; omega
      have e : ∀ y' : ι → Y, walkYZ (k6ptReg μ ι) rest y' z =
          ∏ i, walkYZ μ (rest.map fun x => x i) (y' i) (z i) := fun y' => ih rest y' z hl
      rw [walkYZ, Matrix.mul_apply]
      simp only [List.map_cons, walkYZ, Matrix.mul_apply]
      calc ∑ y', (∑ z', stepYZ (k6ptReg μ ι) x₁ y z' * stepZY (k6ptReg μ ι) x₂ z' y') *
            walkYZ (k6ptReg μ ι) rest y' z
          = ∑ y' : ι → Y, ∑ z' : ι → Z, ∏ i, (stepYZ μ (x₁ i) (y i) (z' i) *
              stepZY μ (x₂ i) (z' i) (y' i) * walkYZ μ (rest.map fun x => x i) (y' i) (z i)) := by
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [e, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z' _ => ?_
            rw [k6pt_stepYZ_reg, k6pt_stepZY_reg, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = ∏ i, ∑ y', ∑ z', (stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y' *
              walkYZ μ (rest.map fun x => x i) y' (z i)) :=
            k6pt_sum_pi_two (fun i y' z' => stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y' *
              walkYZ μ (rest.map fun x => x i) y' (z i))
        _ = _ := by
            refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.sum_mul]

theorem k6pt_walkYY_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι] [DecidableEq ι]
    (xs : List (ι → X)) (hxs : Even xs.length) (y y' : ι → Y) :
    walkYY (k6ptReg μ ι) xs y y' = ∏ i, walkYY μ (xs.map fun x => x i) (y i) (y' i) := by
  obtain ⟨m, hm⟩ := hxs
  have hm' : xs.length = 2 * m := by omega
  clear hm
  induction m generalizing xs y y' with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hm')
    subst this
    simp only [walkYY, List.map_nil]
    by_cases hy : y = y'
    · subst hy; simp
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ y' i := by
        by_contra hc
        exact hy (funext fun i => by by_contra hne; exact hc ⟨i, hne⟩)
      rw [Matrix.one_apply_ne hy]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply_ne hi])).symm
  | succ m ih =>
    rcases xs with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
    · simp at hm'
    · simp only [List.length_singleton] at hm'
      omega
    · have hl : rest.length = 2 * m := by simp at hm'; omega
      have e : ∀ y'' : ι → Y, walkYY (k6ptReg μ ι) rest y'' y' =
          ∏ i, walkYY μ (rest.map fun x => x i) (y'' i) (y' i) := fun y'' => ih rest y'' y' hl
      rw [walkYY, Matrix.mul_apply]
      simp only [List.map_cons, walkYY, Matrix.mul_apply]
      calc ∑ y'', (∑ z', stepYZ (k6ptReg μ ι) x₁ y z' * stepZY (k6ptReg μ ι) x₂ z' y'') *
            walkYY (k6ptReg μ ι) rest y'' y'
          = ∑ y'' : ι → Y, ∑ z' : ι → Z, ∏ i, (stepYZ μ (x₁ i) (y i) (z' i) *
              stepZY μ (x₂ i) (z' i) (y'' i) * walkYY μ (rest.map fun x => x i) (y'' i) (y' i)) := by
            refine Finset.sum_congr rfl fun y'' _ => ?_
            rw [e, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z' _ => ?_
            rw [k6pt_stepYZ_reg, k6pt_stepZY_reg, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = ∏ i, ∑ y'', ∑ z', (stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y'' *
              walkYY μ (rest.map fun x => x i) y'' (y' i)) :=
            k6pt_sum_pi_two (fun i y'' z' => stepYZ μ (x₁ i) (y i) z' * stepZY μ (x₂ i) z' y'' *
              walkYY μ (rest.map fun x => x i) y'' (y' i))
        _ = _ := by
            refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun y'' _ => ?_
            rw [Finset.sum_mul]

theorem k6pt_pathWeight_reg (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (w : Fin ℓ → ι → X) (y : ι → Y) (z : ι → Z) :
    pathWeight (k6ptReg μ ι) ℓ hℓ w y z =
      ∏ i, pathWeight μ ℓ hℓ (fun k => w k i) (y i) (z i) := by
  obtain ⟨m, hm⟩ := hℓ
  unfold pathWeight
  rw [k6pt_margY_reg, k6pt_walkYZ_reg μ ι _ (by simp [hm]), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.map_ofFn]
  rfl

omit [DecidableEq X] in
private lemma k6pt_inequality_sum_pathX (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ)
    (G : (Fin ℓ → X) → Y → Z → ℂ) :
    ∑ q : PathX μ ℓ hℓ × Y × Z,
        (pathWeight μ ℓ hℓ q.1.1 q.2.1 q.2.2 : ℂ) * G q.1.1 q.2.1 q.2.2 =
      ∑ r : (Fin ℓ → X) × Y × Z, (pathWeight μ ℓ hℓ r.1 r.2.1 r.2.2 : ℂ) * G r.1 r.2.1 r.2.2 := by
  refine Fintype.sum_of_injective (fun q : PathX μ ℓ hℓ × Y × Z => (q.1.1, q.2)) ?_ _ _ ?_ ?_
  rotate_left 2
  · intro q; rfl
  · rintro ⟨⟨w, hw⟩, y, z⟩ ⟨⟨w', hw'⟩, y', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · intro r hr
    have : pathWeight μ ℓ hℓ r.1 r.2.1 r.2.2 = 0 := by
      by_contra hne
      exact hr ⟨(⟨r.1, r.2.1, r.2.2, hne⟩, r.2.1, r.2.2), rfl⟩
    simp [this]

/-- `(μ^+)^{⊗ι}` (the product of the path-trick distributions) against the path trick of the
regrouped product measure. -/
theorem k6pt_cexpect_pathTrick_pi (μ : FinProb (X × Y × Z)) {ℓ : ℕ} (hℓ : Odd ℓ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (G : (Fin ℓ → ι → X) → (ι → Y) → (ι → Z) → ℂ) :
    ((pathTrick μ ℓ hℓ).pi ι).cexpect (fun q =>
        G (fun k i => (q i).1.1 k) (fun i => (q i).2.1) (fun i => (q i).2.2)) =
      (pathTrick (k6ptReg μ ι) ℓ hℓ).cexpect (fun p => G p.1.1 p.2.1 p.2.2) := by
  unfold FinProb.cexpect
  refine Eq.trans ?_ (k6pt_inequality_sum_pathX (k6ptReg μ ι) hℓ (fun w y z => G w y z)).symm
  refine Fintype.sum_of_injective
    (fun q : ι → PathX μ ℓ hℓ × Y × Z =>
      ((fun k i => (q i).1.1 k, fun i => (q i).2.1, fun i => (q i).2.2) :
        (Fin ℓ → ι → X) × (ι → Y) × (ι → Z))) ?_ _ _ ?_ ?_
  rotate_left 2
  · intro q
    simp only
    rw [k6pt_pathWeight_reg]
    rfl
  · intro q q' hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    funext i
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (congrFun h2 i) (congrFun h3 i))
    funext k
    exact congrFun (congrFun h1 k) i
  · intro r hr
    have : pathWeight (k6ptReg μ ι) ℓ hℓ r.1 r.2.1 r.2.2 = 0 := by
      rw [k6pt_pathWeight_reg]
      by_contra hne
      have hne' : ∀ i, pathWeight μ ℓ hℓ (fun k => r.1 k i) (r.2.1 i) (r.2.2 i) ≠ 0 :=
        fun i => Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
      exact hr ⟨fun i => (⟨fun k => r.1 k i, r.2.1 i, r.2.2 i, hne' i⟩, r.2.1 i, r.2.2 i), rfl⟩
    simp [this]

theorem k6pt_walkPi_eq_evenExpect_reg (μ : FinProb (X × Y × Z)) {N : ℕ} (hN : Even N)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) :
    k6ptWalkPi μ N ι f g = k6ptEvenExpect (k6ptReg μ ι) N f g := by
  unfold k6ptWalkPi k6ptEvenExpect
  let e : (ι → (Fin N → X) × Y × Y) ≃ (Fin N → ι → X) × (ι → Y) × (ι → Y) :=
    { toFun := fun p => (fun k i => (p i).1 k, fun i => (p i).2.1, fun i => (p i).2.2)
      invFun := fun q i => (fun k => q.1 k i, q.2.1 i, q.2.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc _ = ∑ q : (Fin N → ι → X) × (ι → Y) × (ι → Y),
        ((margY (k6ptReg μ ι) q.2.1 * walkYY (k6ptReg μ ι) (List.ofFn q.1) q.2.1 q.2.2 : ℝ) : ℂ) *
          (k6ptAlt f q.1 * (g q.2.1 * star (g q.2.2))) := by
        refine Fintype.sum_equiv e _ _ (fun p => ?_)
        show _ = ((margY (k6ptReg μ ι) (fun i => (p i).2.1) *
          walkYY (k6ptReg μ ι) (List.ofFn (fun k i => (p i).1 k)) (fun i => (p i).2.1)
            (fun i => (p i).2.2) : ℝ) : ℂ) * _
        rw [k6pt_margY_reg, k6pt_walkYY_reg μ ι _ (by simpa using hN), ← Finset.prod_mul_distrib]
        simp only [List.map_ofFn]
        rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

/- ### n-fold statements -/

private lemma k6pt_hTilde_eq_condZPi (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (z : ι → Z) :
    k6ptHTilde μ ι f g z = condZPi μ ι f g z := by
  unfold k6ptHTilde k6ptCondC condZPi
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)).symm _ _
    (fun p => ?_)
  rw [k6pt_margZ_reg, Finset.prod_div_distrib]
  rfl

private lemma k6pt_hTilde_core_reg (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    (∀ z, ‖k6ptHTilde μ ι f g z‖ ≤ 1) ∧
    ((μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        k6ptHTilde μ ι f g (fun i => (p i).2.2)) =
      ((∑ z : ι → Z, (∏ i, margZ μ (z i)) * ‖k6ptHTilde μ ι f g z‖ ^ 2 : ℝ) : ℂ)) ∧
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ 2 ≤
      ∑ z : ι → Z, (∏ i, margZ μ (z i)) * ‖k6ptHTilde μ ι f g z‖ ^ 2 := by
  have hc := k6pt_hTilde_core (k6ptReg μ ι) f g h hf hg hh
  have e1 := k6pt_cexpect_reg μ ι (fun x y z => f x * g y * k6ptHTilde μ ι f g z)
  have e2 := k6pt_cexpect_reg μ ι (fun x y z => f x * g y * h z)
  simp only [k6pt_margZ_reg] at hc
  refine ⟨hc.1, ?_, ?_⟩
  · rw [e1]
    exact hc.2.1
  · rw [e2]
    exact hc.2.2

/-- CSP_6 `lemma:pathtrick#h-tilde-reduction`. -/
theorem k6pt_hTilde_reduction (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    (∀ z, ‖k6ptHTilde μ ι f g z‖ ≤ 1) ∧
    ((μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        k6ptHTilde μ ι f g (fun i => (p i).2.2)) =
      ((∑ z : ι → Z, (∏ i, margZ μ (z i)) * ‖k6ptHTilde μ ι f g z‖ ^ 2 : ℝ) : ℂ)) ∧
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ 2 ≤
      ∑ z : ι → Z, (∏ i, margZ μ (z i)) * ‖k6ptHTilde μ ι f g z‖ ^ 2 := by
  exact k6pt_hTilde_core_reg μ ι f g h hf hg hh

/-- the source's conclusion `|𝔼 f g h̃| ≥ ε²` from `|𝔼 f g h| ≥ ε` (`ε ≥ 0`, TYPING). -/
theorem k6pt_hTilde_reduction_eps (μ : FinProb (X × Y × Z)) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ε ≤ ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖) :
    ε ^ 2 ≤ ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        k6ptHTilde μ ι f g (fun i => (p i).2.2))‖ := by
  have h2 := (k6pt_hTilde_core_reg μ ι f g h hf hg hh).2
  have h0 : 0 ≤ ∑ z : ι → Z, (∏ i, margZ μ (z i)) * ‖k6ptHTilde μ ι f g z‖ ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => margZ_nonneg μ (z i)) (sq_nonneg _)
  rw [h2.1, Complex.norm_real, Real.norm_of_nonneg h0]
  exact le_trans (pow_le_pow_left₀ hε hE 2) h2.2

/-- CSP_6 `eq:biginduct` (the printed bound is true, the Markov gluing is
`k6pt_evenExpect_double`). -/
theorem k6pt_biginduct (μ : FinProb (X × Y × Z)) {r : ℕ} (hr : 1 ≤ r) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ (2 ^ r) ≤ ‖k6ptWalkPi μ (2 ^ r) ι f g‖ := by
  have hc := k6pt_biginduct_core (k6ptReg μ ι) hr f g h hf hg hh
  have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).2 even_two
  have e : (μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
      h (fun i => (p i).2.2)) =
      ∑ p : (ι → X) × (ι → Y) × (ι → Z), ((k6ptReg μ ι).prob p : ℂ) * (f p.1 * g p.2.1 * h p.2.2) :=
    k6pt_cexpect_reg μ ι (fun x y z => f x * g y * h z)
  rw [e, k6pt_walkPi_eq_evenExpect_reg μ hev ι f g]
  exact hc

theorem k6pt_biginduct_eps (μ : FinProb (X × Y × Z)) {r : ℕ} (hr : 1 ≤ r) (ι : Type)
    [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ε ≤ ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖) :
    ε ^ (2 ^ r) ≤ ‖k6ptWalkPi μ (2 ^ r) ι f g‖ := by
  exact le_trans (pow_le_pow_left₀ hε hE _) (k6pt_biginduct μ hr ι f g h hf hg hh)

/-- CSP_6 `lemma:pathtrick`, `x` path trick, `ℓ = 2^r - 1`: `|𝔼_{μ^{⊗ι}} f g h|^{2^r} ≤
|𝔼_{(μ⁺)^{⊗ι}} f⁺ g h̃|`. -/
theorem k6pt_pathtrick (μ : FinProb (X × Y × Z)) {r ℓ : ℕ} (hℓ : Odd ℓ) (hℓt : ℓ = 2 ^ r - 1)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (h : (ι → Z) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ (2 ^ r) ≤
      ‖((pathTrick μ ℓ hℓ).pi ι).cexpect (fun q =>
        k6ptAlt f (fun k i => (q i).1.1 k) * g (fun i => (q i).2.1) *
          k6ptHTilde μ ι f g (fun i => (q i).2.2))‖ := by
  have := from_mu_to_path_tensor μ hℓ hℓt ι f g h hf hg hh
  simp only [← k6pt_hTilde_eq_condZPi] at this
  exact this

/-- CSP_6 `lemma:pathtrick` in the source's `∃` form. -/
theorem k6pt_pathtrick_exists (μ : FinProb (X × Y × Z)) {r ℓ : ℕ} (hℓ : Odd ℓ)
    (hℓt : ℓ = 2 ^ r - 1) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ)
    (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hh : ∀ z, ‖h z‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ε ≤ ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖) :
    ∃ (fp : (ι → PathX μ ℓ hℓ) → ℂ) (ht : (ι → Z) → ℂ),
      (∀ q, ‖fp q‖ ≤ 1) ∧ (∀ z, ‖ht z‖ ≤ 1) ∧
      (∀ q, fp q = k6ptAlt f (fun k i => (q i).1 k)) ∧
      ε ^ (2 ^ r) ≤ ‖((pathTrick μ ℓ hℓ).pi ι).cexpect (fun q =>
        fp (fun i => (q i).1) * g (fun i => (q i).2.1) * ht (fun i => (q i).2.2))‖ := by
  refine ⟨fun q => k6ptAlt f (fun k i => (q i).1 k), k6ptHTilde μ ι f g,
    fun q => norm_k6ptAlt_le_one f (fun x => hf (x)) _,
    (k6pt_hTilde_core_reg μ ι f g h hf hg hh).1, fun q => rfl, ?_⟩
  exact le_trans (pow_le_pow_left₀ hε hE _) (k6pt_pathtrick μ hℓ hℓt ι f g h hf hg hh)

/-- CSP_6 `lemma:pathtrick`, `y` path trick: `f` (the start function) is kept, `g` (the label
function) becomes `g⁺`, `h` becomes `h̃`. -/
theorem k6pt_pathtrickY (μ : FinProb (X × Y × Z)) {r : ℕ} (hr : 1 ≤ r) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ (2 ^ r) ≤
      ‖((k6ptTrickY μ r hr).pi ι).cexpect (fun q =>
        f (fun i => (q i).1) * k6ptAlt g (fun k i => (q i).2.1.1 k) *
          k6ptHTilde (k6ptViewY μ) ι g f (fun i => (q i).2.2))‖ := by
  have key := k6pt_pathtrick (k6ptViewY μ) (r := r) (k6pt_odd hr) rfl ι g f h hg hf hh
  have hL : ((k6ptViewY μ).pi ι).cexpect (fun p => g (fun i => (p i).1) *
      f (fun i => (p i).2.1) * h (fun i => (p i).2.2)) =
      (μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2)) := by
    rw [k6ptViewY, k6pt_cexpect_pi_perm]
    congr 1
    funext p
    simp only [k6ptEqY, Equiv.coe_fn_mk]
    ring
  have hR : ((pathTrick (k6ptViewY μ) (2 ^ r - 1) (k6pt_odd hr)).pi ι).cexpect (fun q =>
        k6ptAlt g (fun k i => (q i).1.1 k) * f (fun i => (q i).2.1) *
          k6ptHTilde (k6ptViewY μ) ι g f (fun i => (q i).2.2)) =
      ((k6ptTrickY μ r hr).pi ι).cexpect (fun q =>
        f (fun i => (q i).1) * k6ptAlt g (fun k i => (q i).2.1.1 k) *
          k6ptHTilde (k6ptViewY μ) ι g f (fun i => (q i).2.2)) := by
    rw [k6ptTrickY, k6pt_cexpect_pi_perm]
    congr 1
    funext q
    simp only [k6ptEqY, Equiv.coe_fn_mk]
    ring
  rw [hL, hR] at key
  exact key

/-- CSP_6 `lemma:pathtrick`, `z` path trick: `f` kept, `h` (the label function) becomes `h⁺`,
`g` becomes `g̃`. -/
theorem k6pt_pathtrickZ (μ : FinProb (X × Y × Z)) {r : ℕ} (hr : 1 ≤ r) (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖ ^ (2 ^ r) ≤
      ‖((k6ptTrickZ μ r hr).pi ι).cexpect (fun q =>
        f (fun i => (q i).1) * k6ptHTilde (k6ptViewZ μ) ι h f (fun i => (q i).2.1) *
          k6ptAlt h (fun k i => (q i).2.2.1 k))‖ := by
  have key := k6pt_pathtrick (k6ptViewZ μ) (r := r) (k6pt_odd hr) rfl ι h f g hh hf hg
  have hL : ((k6ptViewZ μ).pi ι).cexpect (fun p => h (fun i => (p i).1) *
      f (fun i => (p i).2.1) * g (fun i => (p i).2.2)) =
      (μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2)) := by
    rw [k6ptViewZ, k6pt_cexpect_pi_perm]
    congr 1
    funext p
    simp only [k6ptEqZ, Equiv.coe_fn_mk]
    ring
  have hR : ((pathTrick (k6ptViewZ μ) (2 ^ r - 1) (k6pt_odd hr)).pi ι).cexpect (fun q =>
        k6ptAlt h (fun k i => (q i).1.1 k) * f (fun i => (q i).2.1) *
          k6ptHTilde (k6ptViewZ μ) ι h f (fun i => (q i).2.2)) =
      ((k6ptTrickZ μ r hr).pi ι).cexpect (fun q =>
        f (fun i => (q i).1) * k6ptHTilde (k6ptViewZ μ) ι h f (fun i => (q i).2.1) *
          k6ptAlt h (fun k i => (q i).2.2.1 k)) := by
    rw [k6ptTrickZ, k6pt_cexpect_pi_perm]
    congr 1
    funext q
    simp only [k6ptEqZ, Equiv.symm_mk, Equiv.coe_fn_mk]
    ring
  rw [hL, hR] at key
  exact key

/-- CSP_6 `eq:3path`: after the `y` path trick (`r₁`), the `z` path trick (`r₂`) and the `x` path trick
with `r = 2`, there are `1`-bounded `g'`, `h'` with correlation at least `ε^{2^{r₁+r₂+2}}` for
`f(x₁) conj f(x₂) f(x₃) g'(y) h'(z)` under `(μ⁺)^{⊗ι}`; the correlation bound holds for all
`r₁, r₂ ≥ 1` (no connectivity hypothesis is needed for it). -/
theorem k6pt_eq3path (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (h : (ι → Z) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1) :
    ∃ (g' : (ι → K6ptGam μ r₁ hr₁) → ℂ) (h' : (ι → K6ptPhi μ r₁ hr₁ r₂ hr₂) → ℂ),
      (∀ y, ‖g' y‖ ≤ 1) ∧ (∀ z, ‖h' z‖ ≤ 1) ∧
      ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
          h (fun i => (p i).2.2))‖ ^ (2 ^ (r₁ + r₂ + 2)) ≤
        ‖((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).pi ι).cexpect (fun q =>
          f (fun i => (q i).1.1 0) * star (f (fun i => (q i).1.1 1)) *
            f (fun i => (q i).1.1 2) * g' (fun i => (q i).2.1) *
              h' (fun i => (q i).2.2))‖ := by
  have h1 := k6pt_pathtrickY μ hr₁ ι f g h hf hg hh
  have hg1 : ∀ y : ι → K6ptGam μ r₁ hr₁, ‖k6ptAlt g (fun k i => (y i).1 k)‖ ≤ 1 :=
    fun y => norm_k6ptAlt_le_one g hg _
  have hh1 : ∀ z, ‖k6ptHTilde (k6ptViewY μ) ι g f z‖ ≤ 1 :=
    (k6pt_hTilde_reduction (k6ptViewY μ) ι g f (fun _ => 0) hg hf (fun _ => by simp)).1
  have h2 := k6pt_pathtrickZ (k6ptMu1 μ r₁ hr₁) hr₂ ι f
    (fun y => k6ptAlt g (fun k i => (y i).1 k)) (k6ptHTilde (k6ptViewY μ) ι g f) hf hg1 hh1
  have hg2 : ∀ y, ‖k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f)
      f y‖ ≤ 1 :=
    (k6pt_hTilde_reduction (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f
      (fun _ => 0) hh1 hf (fun _ => by simp)).1
  have hh2 : ∀ z : ι → K6ptPhi μ r₁ hr₁ r₂ hr₂,
      ‖k6ptAlt (k6ptHTilde (k6ptViewY μ) ι g f) (fun k i => (z i).1 k)‖ ≤ 1 :=
    fun z => norm_k6ptAlt_le_one _ hh1 _
  have h3 := k6pt_pathtrick (k6ptMu2 μ r₁ hr₁ r₂ hr₂) (r := 2) (ℓ := 3) k6pt_odd_three
    (by norm_num) ι f
    (k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f)
    (fun z => k6ptAlt (k6ptHTilde (k6ptViewY μ) ι g f) (fun k i => (z i).1 k)) hf hg2 hh2
  refine ⟨k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f,
    k6ptHTilde (k6ptMu2 μ r₁ hr₁ r₂ hr₂) ι f
      (k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f),
    hg2, (k6pt_hTilde_reduction (k6ptMu2 μ r₁ hr₁ r₂ hr₂) ι f _ (fun _ => 0) hf hg2
      (fun _ => by simp)).1, ?_⟩
  have e3 : ((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).pi ι).cexpect (fun q =>
      f (fun i => (q i).1.1 0) * star (f (fun i => (q i).1.1 1)) *
        f (fun i => (q i).1.1 2) *
          k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f
            (fun i => (q i).2.1) *
          k6ptHTilde (k6ptMu2 μ r₁ hr₁ r₂ hr₂) ι f
            (k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f)
            (fun i => (q i).2.2)) =
      ((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).pi ι).cexpect (fun q =>
        k6ptAlt f (fun k i => (q i).1.1 k) *
          k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f
            (fun i => (q i).2.1) *
          k6ptHTilde (k6ptMu2 μ r₁ hr₁ r₂ hr₂) ι f
            (k6ptHTilde (k6ptViewZ (k6ptMu1 μ r₁ hr₁)) ι (k6ptHTilde (k6ptViewY μ) ι g f) f)
            (fun i => (q i).2.2)) := by
    unfold FinProb.cexpect
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [k6ptAlt, Fin.prod_univ_three]
    simp
  rw [e3]
  have hA := pow_le_pow_left₀ (by positivity) h1 (2 ^ r₂)
  have hB := pow_le_pow_left₀ (by positivity) (hA.trans h2) (2 ^ 2)
  have hC := hB.trans h3
  rw [← pow_mul, ← pow_mul] at hC
  have e : 2 ^ r₁ * (2 ^ r₂ * 2 ^ 2) = 2 ^ (r₁ + r₂ + 2) := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [e] at hC
  exact hC

theorem k6pt_eq3path_eps (μ : FinProb (X × Y × Z)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g : (ι → Y) → ℂ)
    (h : (ι → Z) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ε ≤ ‖(μ.pi ι).cexpect (fun p => f (fun i => (p i).1) * g (fun i => (p i).2.1) *
        h (fun i => (p i).2.2))‖) :
    ∃ (g' : (ι → K6ptGam μ r₁ hr₁) → ℂ) (h' : (ι → K6ptPhi μ r₁ hr₁ r₂ hr₂) → ℂ),
      (∀ y, ‖g' y‖ ≤ 1) ∧ (∀ z, ‖h' z‖ ≤ 1) ∧
      ε ^ (2 ^ (r₁ + r₂ + 2)) ≤
        ‖((k6ptMuPlus μ r₁ hr₁ r₂ hr₂).pi ι).cexpect (fun q =>
          f (fun i => (q i).1.1 0) * star (f (fun i => (q i).1.1 1)) *
            f (fun i => (q i).1.1 2) * g' (fun i => (q i).2.1) *
              h' (fun i => (q i).2.2))‖ := by
  obtain ⟨g', h', hg', hh', hb⟩ := k6pt_eq3path μ hr₁ hr₂ ι f g h hf hg hh
  exact ⟨g', h', hg', hh', le_trans (pow_le_pow_left₀ hε hE _) hb⟩

end K6ptTensor
end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.Frozen.NoiseKernel -/
/-
# Frozen definition: the one-coordinate noise kernel

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The one-coordinate `ρ`-correlated kernel: `y = x` with probability `ρ`, and otherwise
`y ∼ π` independently of `x`. -/
def noiseKernel (π : FinProb α) (ρ : ℝ) (a b : α) : ℝ :=
  ρ * (if a = b then 1 else 0) + (1 - ρ) * π.prob b

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.StepSet -/
/-
# Frozen definition: the step set `Y`

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

/-- The step set `Y = {0, 2, 3, …, M}`. -/
def stepSet (M : ℕ) : Finset ℕ := insert 0 (Icc 2 M)

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.PolyTerm -/
/-
# Frozen definition: the polynomial terms `P_j`

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

/-- `P_j(y) = (y₁^j, …, y_n^j)` for `j ≥ 1`, and `P_0(y) = 0`, so that the progression
`x + P_0(y), …, x + P_{k-1}(y)` is `x, x + P_1(y), …, x + P_{k-1}(y)`. -/
def polyTerm {ι : Type*} {p : ℕ} (j : ℕ) (y : ι → ZMod p) : ι → ZMod p :=
  fun i => if j = 0 then 0 else y i ^ j

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.HasRestrictedProgression -/
/-
# Frozen definition: restricted progressions in `A`

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

/-- `A` contains a nontrivial restricted `k`-term polynomial progression
`x, x + P_1(y), …, x + P_{k-1}(y)` with `y ∈ Y^n \ {0}`, and its `k` points are pairwise
distinct. -/
def HasRestrictedProgression {ι : Type*} (p M k : ℕ) (A : Set (ι → ZMod p)) : Prop :=
  ∃ x y : ι → ZMod p, (∀ i, ∃ t ∈ stepSet M, y i = t) ∧ y ≠ 0 ∧
    (∀ j : Fin k, x + polyTerm j y ∈ A) ∧ Function.Injective fun j : Fin k => x + polyTerm j y

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Defs -/
/-
# Definitions

The objects of the paper, stated with as little machinery as possible. The definitions that
carry the meaning of the frozen statements live one per file in `RestrictedPolynomials.Frozen`
(`FinProb.pi`, `FinProb.support`, `noiseKernel`, `stepSet`, `polyTerm`,
`HasRestrictedProgression`, ...) and the structure `FinProb` in `RestrictedPolynomials.FinProb`;
this file imports them and adds the rest.

* `FinProb.expect`, `FinProb.marginal`, `FinProb.uniform` : expectation, marginals and the
  uniform distribution.
* `noiseOp`, `stab` : the noise operator `N_ρ` and the stability `Stab_ρ` (Section 2).
* `condExp`, `esPart`, `lowDegWeight` : the Efron–Stein decomposition and `W_{≤d}` (Section 2).
* `IsAbelianEmbedding`, `NoNontrivialAbelianEmbedding` : Definition 1.3.

Coordinates are indexed by an arbitrary finite type `ι` rather than `Fin n`, because
restricting to a coordinate fiber produces the index type `↥S` for `S : Finset ι`.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

/- ## Finite probability distributions -/

namespace FinProb

variable {α : Type*} [Fintype α]

/-- `𝔼_π f = ∑ₓ π(x) f(x)`. -/
def expect (π : FinProb α) (f : α → ℝ) : ℝ := ∑ a, π.prob a * f a

/-- The marginal of a distribution on `Fin k → α` on its `j`-th coordinate. -/
def marginal [DecidableEq α] {k : ℕ} (μ : FinProb (Fin k → α)) (j : Fin k) : FinProb α where
  prob a := ∑ t with t j = a, μ.prob t
  nonneg _ := sum_nonneg fun t _ => μ.nonneg t
  sum_eq_one := by
    rw [← μ.sum_eq_one, ← sum_fiberwise univ (fun t => t j) μ.prob]

/-- The uniform distribution. -/
def uniform [Nonempty α] : FinProb α where
  prob _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by simp

end FinProb

/- ## Noise operator and stability -/

section Noise

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The noise operator `N_ρ = N_ρ^{⊗ι}`: the noise is applied independently in each coordinate,
`N_ρ f(x) = 𝔼_{y ∼_ρ x} f(y)`. -/
def noiseOp (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ y, (∏ i, noiseKernel π ρ (x i) (y i)) * f y

/-- The stability `Stab_ρ(f) = ⟨f, N_ρ f⟩_{L²(π^{⊗ι})}`. -/
def stab (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℝ) : ℝ :=
  (π.pi ι).expect fun x => f x * noiseOp π ρ f x

/- ## Efron–Stein decomposition -/

/-- The conditional expectation `𝔼(f(y) | y_T = x_T)`: the coordinates in `T` are fixed to
those of `x` and the others are averaged over `π`. -/
def condExp (π : FinProb α) (T : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  (π.pi ι).expect fun y => f (T.piecewise x y)

/-- The Efron–Stein component
`f^{=S} = ∑_{T ⊆ S} (-1)^{|S \ T|} 𝔼(f | x_T)`. -/
def esPart (π : FinProb α) (S : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * condExp π T f x

/-- The weight at degree at most `d`, `W_{≤d}(f) = ∑_{|S| ≤ d} ‖f^{=S}‖₂²`. -/
def lowDegWeight (π : FinProb α) (d : ℕ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ S with S.card ≤ d, (π.pi ι).expect fun x => esPart π S f x ^ 2

end Noise

/- ## Abelian embeddings (Definition 1.3) -/

section Embedding

variable {α : Type*} {k : ℕ}

/-- Maps `σ i : α → G` form an abelian embedding of `S ⊆ α^k` if `∑ᵢ σᵢ(aᵢ) = 0` on `S`. -/
def IsAbelianEmbedding (S : Set (Fin k → α)) {G : Type*} [AddCommGroup G]
    (σ : Fin k → α → G) : Prop :=
  ∀ a ∈ S, ∑ i, σ i (a i) = 0

/-- Every abelian embedding of `S`, into every abelian group, is trivial (all maps constant). -/
def NoNontrivialAbelianEmbedding (S : Set (Fin k → α)) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (σ : Fin k → α → G), IsAbelianEmbedding S σ →
    ∀ i a b, σ i a = σ i b

end Embedding

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Expect -/
/-
# Expectations under finite product measures

Basic facts about `FinProb.expect` and the product measure `FinProb.pi`: linearity, positivity,
independence of coordinates, the "swap" symmetry used for conditional expectations, and
marginalization onto a subset of the coordinates.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α] (π : FinProb α)

/- ### Linearity and positivity -/

@[simp] lemma expect_const (c : ℝ) : π.expect (fun _ => c) = c := by
  simp [expect, ← sum_mul, π.sum_eq_one]

lemma expect_add (f g : α → ℝ) : π.expect (fun a => f a + g a) = π.expect f + π.expect g := by
  simp [expect, mul_add, sum_add_distrib]

lemma expect_sub (f g : α → ℝ) : π.expect (fun a => f a - g a) = π.expect f - π.expect g := by
  simp [expect, mul_sub, sum_sub_distrib]

lemma expect_const_mul (c : ℝ) (f : α → ℝ) :
    π.expect (fun a => c * f a) = c * π.expect f := by
  simp [expect, mul_sum, mul_left_comm]

lemma expect_mul_const (c : ℝ) (f : α → ℝ) :
    π.expect (fun a => f a * c) = π.expect f * c := by
  simp [expect, sum_mul, mul_assoc]

lemma expect_neg (f : α → ℝ) : π.expect (fun a => -f a) = -π.expect f := by
  simp [expect]

lemma expect_sum {β : Type*} (s : Finset β) (f : β → α → ℝ) :
    π.expect (fun a => ∑ b ∈ s, f b a) = ∑ b ∈ s, π.expect (f b) := by
  simp only [expect, mul_sum]
  exact sum_comm

lemma expect_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : π.expect f = π.expect g := by
  simp [expect, h]

lemma expect_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : π.expect f ≤ π.expect g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (π.nonneg a)

lemma expect_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ π.expect f :=
  sum_nonneg fun a _ => mul_nonneg (π.nonneg a) (h a)

lemma expect_le_const {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : π.expect f ≤ c := by
  simpa using π.expect_mono h

lemma const_le_expect {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ π.expect f := by
  simpa using π.expect_mono h

lemma abs_expect_le (f : α → ℝ) : |π.expect f| ≤ π.expect fun a => |f a| := by
  unfold expect
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul, abs_of_nonneg (π.nonneg _)]

/-- If the expectation of a nonnegative function is positive, the function is positive
somewhere. -/
lemma exists_pos_of_expect_pos {f : α → ℝ} (h : 0 < π.expect f) : ∃ a, 0 < f a := by
  by_contra! hf
  have : π.expect f ≤ 0 := π.expect_le_const hf
  linarith

/-- A function whose expectation is at least `c` exceeds `c` somewhere, or equals it. -/
lemma exists_ge_of_le_expect {f : α → ℝ} {c : ℝ} (h : c ≤ π.expect f) : ∃ a, c ≤ f a := by
  by_contra! hf
  have hne : Nonempty α := by
    by_contra hα
    rw [not_nonempty_iff] at hα
    have := π.sum_eq_one
    simp at this
  obtain ⟨a₀⟩ := hne
  have hlt : π.expect f < c := by
    have hpos : ∃ a, 0 < π.prob a := by
      by_contra! h0
      have : ∑ a, π.prob a ≤ 0 := sum_nonpos fun a _ => h0 a
      linarith [π.sum_eq_one]
    obtain ⟨a, ha⟩ := hpos
    have : π.expect f < π.expect fun _ => c := by
      unfold expect
      refine sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hf b).le (π.nonneg b))
        ⟨a, mem_univ _, mul_lt_mul_of_pos_left (hf a) ha⟩
    simpa using this
  linarith

/- ### The product measure -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pi_prob (x : ι → α) : (π.pi ι).prob x = ∏ i, π.prob (x i) := rfl

/-- Independence: the expectation of a product of functions of distinct coordinates is the
product of the expectations. -/
lemma expect_pi_prod (g : ι → α → ℝ) :
    (π.pi ι).expect (fun x => ∏ i, g i (x i)) = ∏ i, π.expect (g i) := by
  simp only [expect, pi_prob, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i a => π.prob a * g i a).symm

/-- Double expectations under `π^{⊗ι} ⊗ π^{⊗ι}` as a single sum over pairs. -/
lemma expect_expect (F : (ι → α) → (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => (π.pi ι).expect fun y => F x y) =
      ∑ z : (ι → α) × (ι → α), (π.pi ι).prob z.1 * (π.pi ι).prob z.2 * F z.1 z.2 := by
  simp only [expect, mul_sum, Fintype.sum_prod_type, mul_assoc]

/-- The involution `(x, y) ↦ (x_T y_{Tᶜ}, y_T x_{Tᶜ})`, which exchanges the coordinates of `x`
and `y` outside `T`. -/
def swapOutside (T : Finset ι) : ((ι → α) × (ι → α)) ≃ ((ι → α) × (ι → α)) where
  toFun z := (T.piecewise z.1 z.2, T.piecewise z.2 z.1)
  invFun z := (T.piecewise z.1 z.2, T.piecewise z.2 z.1)
  left_inv z := by
    ext i <;> by_cases hi : i ∈ T <;> simp [hi]
  right_inv z := by
    ext i <;> by_cases hi : i ∈ T <;> simp [hi]

omit [Fintype α] [Fintype ι] in
@[simp] lemma swapOutside_apply (T : Finset ι) (z : (ι → α) × (ι → α)) :
    swapOutside T z = (T.piecewise z.1 z.2, T.piecewise z.2 z.1) := rfl

/-- The swap symmetry: exchanging the coordinates of two independent samples outside `T`
preserves the product measure. -/
lemma expect_expect_swap (T : Finset ι) (F : (ι → α) → (ι → α) → ℝ) :
    ((π.pi ι).expect fun x => (π.pi ι).expect fun y =>
        F (T.piecewise x y) (T.piecewise y x)) =
      (π.pi ι).expect fun x => (π.pi ι).expect fun y => F x y := by
  rw [expect_expect, expect_expect]
  refine Fintype.sum_equiv (swapOutside T) _ _ fun z => ?_
  simp only [swapOutside_apply]
  congr 1
  simp only [pi_prob, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi, mul_comm]

/-- Averaging over the coordinates outside `T` of a second sample reproduces the expectation. -/
lemma expect_expect_piecewise (T : Finset ι) (g : (ι → α) → ℝ) :
    ((π.pi ι).expect fun x => (π.pi ι).expect fun y => g (T.piecewise x y)) =
      (π.pi ι).expect g := by
  rw [π.expect_expect_swap T fun x _ => g x]
  simp

/- ### Restricting to a subset of the coordinates -/

/-- The point of `ι → α` that agrees with `v` on `S` and with `u` off `S`. -/
def extend (S : Finset ι) (v : S → α) (u : ι → α) : ι → α :=
  fun i => if h : i ∈ S then v ⟨i, h⟩ else u i

omit [Fintype α] [Fintype ι] in
lemma extend_restrict (S : Finset ι) (x u : ι → α) :
    extend S (fun i => x i) u = S.piecewise x u := by
  ext i
  by_cases hi : i ∈ S <;> simp [extend, hi]

/-- Marginalization: the expectation of a function of the coordinates in `S` only. -/
lemma expect_restrict (S : Finset ι) (g : (S → α) → ℝ) :
    (π.pi ι).expect (fun x => g fun i => x i) = (π.pi S).expect g := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => α
  unfold expect
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [pi_prob]
  have hsplit : ∀ z : (S → α) × ({i // i ∉ S} → α),
      ∏ i, π.prob (e.symm z i) = (∏ i : S, π.prob (z.1 i)) * ∏ i : {i // i ∉ S}, π.prob (z.2 i) := by
    intro z
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
    congr 1
    · exact prod_congr (ext fun _ => by simp) fun i _ => by
        simp [e, Equiv.piEquivPiSubtypeProd, i.2]
    · exact prod_congr (ext fun _ => by simp) fun i _ => by
        simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  have hrestr : ∀ z : (S → α) × ({i // i ∉ S} → α), (fun i : S => e.symm z i) = z.1 := by
    intro z
    ext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  simp only [hsplit, hrestr]
  refine sum_congr rfl fun v _ => ?_
  have hsum : ∑ w : {i // i ∉ S} → α, ∏ i : {i // i ∉ S}, π.prob (w i) = 1 := by
    rw [← Fintype.prod_sum (fun _ a => π.prob a)]
    simp [π.sum_eq_one]
  calc ∑ w : {i // i ∉ S} → α, (∏ i : S, π.prob (v i)) * (∏ i : {i // i ∉ S}, π.prob (w i)) *
          g v
      = (∏ i : S, π.prob (v i)) * g v * ∑ w : {i // i ∉ S} → α, ∏ i : {i // i ∉ S}, π.prob (w i) := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    _ = _ := by rw [hsum, mul_one]

/-- The average of `f` over the free coordinates `S`, with the coordinates outside `S` frozen
to those of `u`, is the average of the restricted function on `α^S`. -/
lemma expect_piecewise_eq_expect_extend (S : Finset ι) (f : (ι → α) → ℝ) (u : ι → α) :
    (π.pi ι).expect (fun x => f (S.piecewise x u)) =
      (π.pi S).expect (fun v => f (extend S v u)) := by
  rw [← π.expect_restrict S fun v => f (extend S v u)]
  simp only [extend_restrict]

/- ### Padding with extra coordinates -/

/-- Adding coordinates on which a function does not depend does not change its expectation. -/
lemma expect_sumInl {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (ι → α) → ℝ) :
    (π.pi (ι ⊕ κ)).expect (fun x => g (x ∘ Sum.inl)) = (π.pi ι).expect g := by
  unfold expect
  rw [← (Equiv.sumArrowEquivProdArrow ι κ α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [pi_prob, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  refine sum_congr rfl fun v _ => ?_
  have hsum : ∑ w : κ → α, ∏ i, π.prob (w i) = 1 := by
    rw [← Fintype.prod_sum (fun _ a => π.prob a)]
    simp [π.sum_eq_one]
  have hcomp : ∀ w : κ → α, (Equiv.sumArrowEquivProdArrow ι κ α).symm (v, w) ∘ Sum.inl = v := by
    intro w; ext i; simp
  simp only [hcomp]
  calc ∑ w : κ → α, (∏ i, π.prob (v i)) * (∏ i, π.prob (w i)) * g v
      = (∏ i, π.prob (v i)) * g v * ∑ w : κ → α, ∏ i, π.prob (w i) := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    _ = _ := by rw [hsum, mul_one]

end FinProb

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.EfronStein -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# The Efron–Stein decomposition

For `π` a distribution on a finite set `α` and `f : α^ι → ℝ`, with `f^{=S}` defined by the
inclusion–exclusion formula of Section 2, we prove:

* `condExp_condExp` : `𝔼(𝔼(f | x_U) | x_T) = 𝔼(f | x_{T ∩ U})`;
* `condExp_esPart` : `𝔼(f^{=S} | x_U) = f^{=S}` if `S ⊆ U`, and `0` otherwise;
* `sum_esPart` : `f = ∑_S f^{=S}`;
* `expect_esPart_mul_esPart` : the components are pairwise orthogonal;
* `noiseOp_eq` : `N_ρ f = ∑_S ρ^{|S|} f^{=S}`;
* `stab_eq` : `Stab_ρ(f) = ∑_S ρ^{|S|} ‖f^{=S}‖₂²`.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (π : FinProb α)

/- ### Two alternating-sum identities -/

/-- Sums over the supersets of `S` are sums over the subsets of its complement. -/
lemma sum_superset {M : Type*} [AddCommMonoid M] (S : Finset ι) (g : Finset ι → M) :
    ∑ T with S ⊆ T, g T = ∑ R ∈ Sᶜ.powerset, g (S ∪ R) := by
  refine sum_nbij' (fun T => T \ S) (fun R => S ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro T _
    rw [mem_powerset]
    intro i hi
    rw [mem_compl]
    exact (mem_sdiff.1 hi).2
  · intro R _
    rw [mem_filter]
    exact ⟨mem_univ _, subset_union_left⟩
  · intro T hT
    exact union_sdiff_of_subset (mem_filter.1 hT).2
  · intro R hR
    rw [mem_powerset] at hR
    have hd : Disjoint S R := disjoint_left.2 fun i hS hRi => by simpa [hS] using hR hRi
    exact union_sdiff_cancel_left hd
  · intro T hT
    rw [union_sdiff_of_subset (mem_filter.1 hT).2]

lemma card_union_compl_part {S R : Finset ι} (hR : R ∈ Sᶜ.powerset) :
    (S ∪ R).card = S.card + R.card := by
  rw [card_union_of_disjoint]
  rw [mem_powerset] at hR
  exact disjoint_left.2 fun i hS hRi => by simpa [hS] using hR hRi

omit [Fintype ι] in
/-- `∑_{m ⊆ x} (-1)^{|m|} = [x = ∅]`, over `ℝ`. -/
lemma sum_powerset_neg_one_pow_card_real (x : Finset ι) :
    ∑ m ∈ x.powerset, (-1 : ℝ) ^ m.card = if x = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := x))
  push_cast at h
  rw [h]

/-- `∑_{T ⊇ S} (-1)^{|T| - |S|} = [S = univ]`. -/
lemma sum_superset_neg_one_pow (S : Finset ι) :
    ∑ T with S ⊆ T, (-1 : ℝ) ^ (T.card - S.card) = if S = univ then 1 else 0 := by
  rw [sum_superset]
  have : ∀ R ∈ Sᶜ.powerset, (-1 : ℝ) ^ ((S ∪ R).card - S.card) = (-1) ^ R.card := by
    intro R hR; rw [card_union_compl_part hR]; simp
  rw [sum_congr rfl this, sum_powerset_neg_one_pow_card_real]
  simp [compl_eq_empty_iff]

/-- `∑_{T ⊇ S} ρ^{|T|} (1-ρ)^{|ι| - |T|} = ρ^{|S|}`. -/
lemma sum_superset_weight (S : Finset ι) (ρ : ℝ) :
    ∑ T with S ⊆ T, ρ ^ T.card * (1 - ρ) ^ (Fintype.card ι - T.card) = ρ ^ S.card := by
  rw [sum_superset]
  have hcompl : Sᶜ.card = Fintype.card ι - S.card := card_compl S
  have : ∀ R ∈ Sᶜ.powerset, ρ ^ (S ∪ R).card * (1 - ρ) ^ (Fintype.card ι - (S ∪ R).card) =
      ρ ^ S.card * (ρ ^ R.card * (1 - ρ) ^ (Sᶜ.card - R.card)) := by
    intro R hR
    rw [card_union_compl_part hR, hcompl, pow_add, Nat.sub_add_eq]
    ring
  rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow]
  simp

/-- `∑_{T ⊆ S} (-1)^{|S| - |T|} = [S = ∅]`. -/
lemma sum_powerset_neg_one_pow_sub (S : Finset ι) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) = if S = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow_card_real S]
  refine sum_nbij' (fun T => S \ T) (fun T => S \ T) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro T _; simp
  · intro T hT; rw [mem_powerset] at hT; exact Finset.sdiff_sdiff_eq_self hT
  · intro T hT; rw [mem_powerset] at hT; exact Finset.sdiff_sdiff_eq_self hT
  · intro T hT; rw [mem_powerset] at hT; rw [card_sdiff_of_subset hT]

/- ### Conditional expectations -/

omit [DecidableEq α] in
lemma condExp_univ (f : (ι → α) → ℝ) (x : ι → α) : condExp π univ f x = f x := by
  simp [condExp]

omit [DecidableEq α] in
lemma condExp_empty (f : (ι → α) → ℝ) (x : ι → α) :
    condExp π ∅ f x = (π.pi ι).expect f := by
  simp [condExp]

omit [DecidableEq α] in
lemma condExp_condExp (T U : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) :
    condExp π T (condExp π U f) x = condExp π (T ∩ U) f x := by
  unfold condExp
  have key : ∀ y z : ι → α,
      U.piecewise (T.piecewise x y) z = (T ∩ U).piecewise x (U.piecewise y z) := by
    intro y z; ext i
    by_cases hU : i ∈ U <;> by_cases hT : i ∈ T <;> simp [hU, hT]
  simp only [key]
  exact π.expect_expect_piecewise U fun w => f ((T ∩ U).piecewise x w)

omit [DecidableEq α] in
lemma condExp_add (T : Finset ι) (f g : (ι → α) → ℝ) (x : ι → α) :
    condExp π T (fun y => f y + g y) x = condExp π T f x + condExp π T g x :=
  (π.pi ι).expect_add _ _

omit [DecidableEq α] in
lemma condExp_const_mul (T : Finset ι) (c : ℝ) (f : (ι → α) → ℝ) (x : ι → α) :
    condExp π T (fun y => c * f y) x = c * condExp π T f x :=
  (π.pi ι).expect_const_mul _ _

omit [DecidableEq α] in
lemma condExp_sum {β : Type*} (s : Finset β) (T : Finset ι) (f : β → (ι → α) → ℝ)
    (x : ι → α) : condExp π T (fun y => ∑ b ∈ s, f b y) x = ∑ b ∈ s, condExp π T (f b) x :=
  (π.pi ι).expect_sum _ _

omit [DecidableEq α] in
lemma condExp_const (T : Finset ι) (c : ℝ) (x : ι → α) : condExp π T (fun _ => c) x = c := by
  simp [condExp]

omit [DecidableEq α] in
/-- Conditional expectation is self-adjoint. -/
lemma expect_condExp_mul (T : Finset ι) (f g : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => condExp π T f x * g x) =
      (π.pi ι).expect (fun x => f x * condExp π T g x) := by
  unfold condExp
  simp only [← FinProb.expect_mul_const, ← FinProb.expect_const_mul]
  have := π.expect_expect_swap T fun x y => f (T.piecewise x y) * g x
  have hpw : ∀ x y : ι → α, T.piecewise (T.piecewise x y) (T.piecewise y x) = x := by
    intro x y; ext i; by_cases hi : i ∈ T <;> simp [hi]
  simp only [hpw] at this
  exact this.symm

/- ### The Efron–Stein components -/

omit [DecidableEq α] in
lemma esPart_add (S : Finset ι) (f g : (ι → α) → ℝ) (x : ι → α) :
    esPart π S (fun y => f y + g y) x = esPart π S f x + esPart π S g x := by
  simp [esPart, condExp_add, mul_add, sum_add_distrib]

omit [DecidableEq α] in
lemma esPart_const_mul (S : Finset ι) (c : ℝ) (f : (ι → α) → ℝ) (x : ι → α) :
    esPart π S (fun y => c * f y) x = c * esPart π S f x := by
  simp [esPart, condExp_const_mul, mul_sum, mul_left_comm]

omit [DecidableEq α] in
lemma esPart_const (S : Finset ι) (c : ℝ) (x : ι → α) :
    esPart π S (fun _ => c) x = if S = ∅ then c else 0 := by
  simp only [esPart, condExp_const, ← sum_mul, sum_powerset_neg_one_pow_sub]
  split_ifs <;> simp

omit [DecidableEq α] in
lemma esPart_sub_const (S : Finset ι) (f : (ι → α) → ℝ) (c : ℝ) (x : ι → α) :
    esPart π S (fun y => f y - c) x = esPart π S f x - if S = ∅ then c else 0 := by
  have h1 := esPart_add π S f (fun _ => -c) x
  have h2 := esPart_const π S (-c) x
  simp only [← sub_eq_add_neg] at h1
  rw [h1, h2]
  split_ifs <;> ring

omit [DecidableEq α] in
lemma esPart_empty (f : (ι → α) → ℝ) (x : ι → α) : esPart π ∅ f x = (π.pi ι).expect f := by
  simp [esPart, condExp_empty]

omit [DecidableEq α] in
/-- `𝔼(f^{=S} | x_U) = f^{=S}` if `S ⊆ U`, and `0` otherwise. -/
lemma condExp_esPart (U S : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) :
    condExp π U (esPart π S f) x = if S ⊆ U then esPart π S f x else 0 := by
  have hexp : condExp π U (esPart π S f) x =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * condExp π (U ∩ T) f x := by
    unfold esPart
    rw [condExp_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [condExp_const_mul, condExp_condExp]
  rw [hexp]
  split_ifs with hSU
  · refine sum_congr rfl fun T hT => ?_
    rw [inter_eq_right.2 ((mem_powerset.1 hT).trans hSU)]
  · obtain ⟨i, hiS, hiU⟩ := not_subset.1 hSU
    rw [← insert_erase hiS, sum_powerset_insert (notMem_erase i S)]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => by simpa using mem_powerset.1 hT h
    have hTc : T.card ≤ (S.erase i).card := card_le_card (mem_powerset.1 hT)
    rw [card_insert_of_notMem (notMem_erase i S), card_insert_of_notMem hiT]
    have hU : U ∩ insert i T = U ∩ T := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hiU]
      · simp [hj]
    rw [hU, Nat.add_sub_add_right, show (S.erase i).card + 1 - T.card =
      (S.erase i).card - T.card + 1 by omega, pow_succ]
    ring

omit [DecidableEq α] in
/-- `f = ∑_S f^{=S}`. -/
lemma sum_esPart (f : (ι → α) → ℝ) (x : ι → α) : ∑ S : Finset ι, esPart π S f x = f x := by
  unfold esPart
  rw [sum_comm' (t' := univ) (s' := fun T => univ.filter (T ⊆ ·))
    (h := fun S T => by simp [mem_powerset])]
  simp only [← sum_mul]
  simp only [sum_superset_neg_one_pow, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]
  exact condExp_univ π f x

omit [DecidableEq α] in
/-- `𝔼(f | x_U) = ∑_{S ⊆ U} f^{=S}`. -/
lemma condExp_eq_sum_esPart (U : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) :
    condExp π U f x = ∑ S ∈ U.powerset, esPart π S f x := by
  have : condExp π U f x = condExp π U (fun y => ∑ S : Finset ι, esPart π S f y) x := by
    simp only [sum_esPart]
  rw [this, condExp_sum]
  simp only [condExp_esPart]
  rw [sum_ite, sum_const_zero, add_zero]
  refine sum_congr (ext fun S => by simp) fun _ _ => rfl

omit [DecidableEq α] in
/-- The Efron–Stein components are pairwise orthogonal. -/
lemma expect_esPart_mul_esPart {S S' : Finset ι} (h : S ≠ S') (f g : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => esPart π S f x * esPart π S' g x) = 0 := by
  wlog hS : ¬ S ⊆ S' generalizing S S' f g
  · have hS' : ¬ S' ⊆ S := fun h' => h (subset_antisymm (not_not.1 hS) h')
    rw [← this (Ne.symm h) g f hS']
    exact (π.pi ι).expect_congr fun x => mul_comm _ _
  obtain ⟨i, hiS, hiS'⟩ := not_subset.1 hS
  set U := univ.erase i
  have hS'U : S' ⊆ U := fun j hj => mem_erase.2 ⟨fun h => hiS' (h ▸ hj), mem_univ j⟩
  have hSU : ¬ S ⊆ U := fun h => by simpa [U] using h hiS
  have h1 : ∀ x, esPart π S' g x = condExp π U (esPart π S' g) x := fun x => by
    rw [condExp_esPart, if_pos hS'U]
  simp only [h1]
  rw [← expect_condExp_mul]
  simp [condExp_esPart, hSU]

omit [DecidableEq α] in
/-- `⟨f, g^{=S}⟩ = ⟨f^{=S}, g^{=S}⟩`. -/
lemma expect_mul_esPart (S : Finset ι) (f g : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => f x * esPart π S g x) =
      (π.pi ι).expect (fun x => esPart π S f x * esPart π S g x) := by
  have : (π.pi ι).expect (fun x => f x * esPart π S g x) =
      (π.pi ι).expect (fun x => ∑ S' : Finset ι, esPart π S' f x * esPart π S g x) := by
    refine (π.pi ι).expect_congr fun x => ?_
    rw [← sum_mul, sum_esPart]
  rw [this, FinProb.expect_sum, sum_eq_single S]
  · intro S' _ hS'
    exact expect_esPart_mul_esPart π hS' f g
  · simp

omit [DecidableEq α] in
/-- Parseval for conditional expectations: `‖𝔼(f | x_U)‖₂² = ∑_{S ⊆ U} ‖f^{=S}‖₂²`. -/
lemma expect_condExp_sq (U : Finset ι) (f : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => condExp π U f x ^ 2) =
      ∑ S ∈ U.powerset, (π.pi ι).expect (fun x => esPart π S f x ^ 2) := by
  simp only [condExp_eq_sum_esPart, sq, sum_mul_sum, FinProb.expect_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single S]
  · intro S' _ hS'
    exact expect_esPart_mul_esPart π (Ne.symm hS') f f
  · intro h; exact absurd hS h

/- ### The noise operator and stability -/

/-- The one-coordinate kernel identity behind `noiseOp_eq_sum_condExp`. -/
lemma sum_prob_piecewise_eq (T : Finset ι) (x y : ι → α) :
    ∑ z : ι → α, (∏ i, π.prob (z i)) * (if T.piecewise x z = y then 1 else 0) =
      (∏ i ∈ T, if x i = y i then (1 : ℝ) else 0) * ∏ i ∈ univ \ T, π.prob (y i) := by
  have hind : ∀ z : ι → α, (if T.piecewise x z = y then (1 : ℝ) else 0) =
      ∏ i, if T.piecewise x z i = y i then (1 : ℝ) else 0 := by
    intro z
    by_cases h : T.piecewise x z = y
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  have hz : ∀ z : ι → α, (∏ i, π.prob (z i)) * (if T.piecewise x z = y then 1 else 0) =
      ∏ i, (fun i a => π.prob a * if (if i ∈ T then x i else a) = y i then (1 : ℝ) else 0)
        i (z i) := by
    intro z
    rw [hind, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T <;> simp [Finset.piecewise, hi]
  rw [sum_congr rfl fun z _ => hz z]
  refine ((Fintype.prod_sum (κ := fun _ : ι => α) fun i a =>
    π.prob a * if (if i ∈ T then x i else a) = y i then (1 : ℝ) else 0).symm).trans ?_
  rw [← prod_mul_prod_compl T, compl_eq_univ_sdiff]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    rw [← sum_mul, π.sum_eq_one, one_mul]
  · refine prod_congr rfl fun i hi => ?_
    have hi' : i ∉ T := (mem_sdiff.1 hi).2
    simp [hi']

lemma noiseKernel_prod_expand (ρ : ℝ) (x y : ι → α) :
    ∏ i, noiseKernel π ρ (x i) (y i) =
      ∑ T : Finset ι, ρ ^ T.card * (1 - ρ) ^ (Fintype.card ι - T.card) *
        ((∏ i ∈ T, if x i = y i then (1 : ℝ) else 0) * ∏ i ∈ univ \ T, π.prob (y i)) := by
  unfold noiseKernel
  rw [prod_add]
  refine sum_congr (by simp) fun T _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset
    (subset_univ T), card_univ]
  ring

lemma kernel_sum_eq_condExp (T : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) :
    ∑ y, ((∏ i ∈ T, if x i = y i then (1 : ℝ) else 0) * ∏ i ∈ univ \ T, π.prob (y i)) * f y =
      condExp π T f x := by
  simp only [← sum_prob_piecewise_eq, sum_mul]
  rw [sum_comm]
  unfold condExp FinProb.expect
  refine sum_congr rfl fun z _ => ?_
  simp only [FinProb.pi_prob, mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

/-- `N_ρ f = ∑_T ρ^{|T|} (1-ρ)^{|ι|-|T|} 𝔼(f | x_T)`. -/
lemma noiseOp_eq_sum_condExp (ρ : ℝ) (f : (ι → α) → ℝ) (x : ι → α) :
    noiseOp π ρ f x =
      ∑ T : Finset ι, ρ ^ T.card * (1 - ρ) ^ (Fintype.card ι - T.card) * condExp π T f x := by
  unfold noiseOp
  simp only [noiseKernel_prod_expand, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← kernel_sum_eq_condExp π T f x, mul_sum]
  refine sum_congr rfl fun y _ => by ring

/-- `N_ρ f = ∑_S ρ^{|S|} f^{=S}`. -/
lemma noiseOp_eq (ρ : ℝ) (f : (ι → α) → ℝ) (x : ι → α) :
    noiseOp π ρ f x = ∑ S : Finset ι, ρ ^ S.card * esPart π S f x := by
  rw [noiseOp_eq_sum_condExp]
  simp only [condExp_eq_sum_esPart, mul_sum]
  rw [sum_comm' (t' := univ) (s' := fun S => univ.filter (S ⊆ ·))
    (h := fun T S => by simp [mem_powerset])]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_mul, sum_superset_weight]

/-- `Stab_ρ(f) = ∑_S ρ^{|S|} ‖f^{=S}‖₂²`. -/
lemma stab_eq (ρ : ℝ) (f : (ι → α) → ℝ) :
    stab π ρ f = ∑ S : Finset ι, ρ ^ S.card * (π.pi ι).expect (fun x => esPart π S f x ^ 2) := by
  unfold stab
  simp only [noiseOp_eq, mul_sum, FinProb.expect_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [show (fun x => f x * (ρ ^ S.card * esPart π S f x)) =
      fun x => ρ ^ S.card * (f x * esPart π S f x) from funext fun x => by ring,
    FinProb.expect_const_mul, expect_mul_esPart]
  simp [sq]

/-- Stability is nondecreasing in `ρ ∈ [0, 1]`. -/
lemma stab_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') (f : (ι → α) → ℝ) :
    stab π ρ f ≤ stab π ρ' f := by
  rw [stab_eq, stab_eq]
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0 h _) ((π.pi ι).expect_nonneg fun x => sq_nonneg _)

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Stability -/
/-
# From stability to low-degree weight

* `stability_lemma` : **Lemma 6.1**. If `Stab_{1-δ}(f - 𝔼f) > δ` for a `{0,1}`-valued `f`, then
  `W_{≤d}(f - 𝔼f) ≥ δ/2` for every integer `d ≥ δ⁻¹ log(2/δ)`.

Proposition 6.6 (`inverse_theorem_all_dims`) is in `InverseAllDims.lean`. That keeps this file
independent of the frozen inverse-theorem draft.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in
/-- `‖f‖₂² = ∑_S ‖f^{=S}‖₂²`. -/
lemma expect_sq_eq_sum (π : FinProb α) (f : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => f x ^ 2) =
      ∑ S : Finset ι, (π.pi ι).expect (fun x => esPart π S f x ^ 2) := by
  have := expect_condExp_sq π univ f
  simp only [condExp_univ] at this
  rw [this]
  exact sum_congr (by simp) fun _ _ => rfl

/-- **Lemma 6.1.** -/
theorem stability_lemma (π : FinProb α) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (d : ℕ)
    (hd : 1 / δ * Real.log (2 / δ) ≤ d)
    (hstab : δ < stab π (1 - δ) fun x => f x - (π.pi ι).expect f) :
    δ / 2 ≤ lowDegWeight π d fun x => f x - (π.pi ι).expect f := by
  set g : (ι → α) → ℝ := fun x => f x - (π.pi ι).expect f with hg
  set w : Finset ι → ℝ := fun S => (π.pi ι).expect fun x => esPart π S g x ^ 2 with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => (π.pi ι).expect_nonneg fun x => sq_nonneg _
  -- `g` has mean zero, so its degree-zero part vanishes
  have hwe : w ∅ = 0 := by
    simp only [hw, esPart_empty, hg, FinProb.expect_sub, FinProb.expect_const, sub_self]
    simp
  -- `‖g‖₂² ≤ 1`
  have hEf0 : 0 ≤ (π.pi ι).expect f :=
    (π.pi ι).expect_nonneg fun x => by rcases hf x with h | h <;> simp [h]
  have hEf1 : (π.pi ι).expect f ≤ 1 :=
    (π.pi ι).expect_le_const fun x => by rcases hf x with h | h <;> simp [h]
  have hnorm : ∑ S : Finset ι, w S ≤ 1 := by
    rw [← expect_sq_eq_sum]
    refine (π.pi ι).expect_le_const fun x => ?_
    rcases hf x with h | h <;> simp only [hg, h] <;> nlinarith
  -- `e^{-δd} ≤ δ/2`
  have hexp : (1 - δ) ^ d ≤ δ / 2 := by
    have h1 : (1 - δ) ^ d ≤ Real.exp (-δ * d) := by
      calc (1 - δ) ^ d ≤ Real.exp (-δ) ^ d :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) d
        _ = Real.exp (-δ * d) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.log (2 / δ) ≤ δ * d := by
      have := mul_le_mul_of_nonneg_left hd hδ0.le
      rwa [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul] at this
    have h3 : Real.exp (-δ * d) ≤ δ / 2 := by
      have : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [← this, Real.exp_le_exp]
      linarith
    linarith
  -- split the stability into low and high degrees
  by_contra! hlow
  rw [stab_eq] at hstab
  have hsplit := sum_filter_add_sum_filter_not univ (fun S : Finset ι => S.card ≤ d)
    fun S => (1 - δ) ^ S.card * w S
  have hlowpart : ∑ S with S.card ≤ d, (1 - δ) ^ S.card * w S ≤ lowDegWeight π d g :=
    sum_le_sum fun S _ => mul_le_of_le_one_left (hw0 S)
      (pow_le_one₀ (by linarith) (by linarith))
  have hhighpart : ∑ S with ¬ S.card ≤ d, (1 - δ) ^ S.card * w S ≤ (1 - δ) ^ d := by
    calc ∑ S with ¬ S.card ≤ d, (1 - δ) ^ S.card * w S
        ≤ ∑ S with ¬ S.card ≤ d, (1 - δ) ^ d * w S := by
          refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (hw0 S)
          simp only [mem_filter] at hS
          exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ ≤ (1 - δ) ^ d * ∑ S : Finset ι, w S := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun S _ _ => hw0 S) (pow_nonneg (by linarith) _)
      _ ≤ (1 - δ) ^ d := mul_le_of_le_one_right (pow_nonneg (by linarith) _) hnorm
  have : stab π (1 - δ) g ≤ lowDegWeight π d g + (1 - δ) ^ d := by
    rw [stab_eq, ← hsplit]
    exact add_le_add hlowpart hhighpart
  rw [← stab_eq] at hstab
  linarith

/- ### Padding -/

/-- Each row of the noise kernel is a probability distribution. -/
lemma sum_noiseKernel (π : FinProb α) (ρ : ℝ) (a : α) : ∑ b, noiseKernel π ρ a b = 1 := by
  simp [noiseKernel, sum_add_distrib, ← mul_sum, π.sum_eq_one]

omit [DecidableEq ι] in
/-- Padding does not change the noise operator. -/
lemma noiseOp_sumInl {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ] (π : FinProb α)
    (ρ : ℝ) (g : (ι → α) → ℝ) (x : ι ⊕ κ → α) :
    noiseOp π ρ (fun y => g (y ∘ Sum.inl)) x = noiseOp π ρ g (x ∘ Sum.inl) := by
  unfold noiseOp
  rw [← (Equiv.sumArrowEquivProdArrow ι κ α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  have hcomp : ∀ (v : ι → α) (w : κ → α),
      (Equiv.sumArrowEquivProdArrow ι κ α).symm (v, w) ∘ Sum.inl = v := by
    intro v w; ext i; simp
  simp only [hcomp]
  refine sum_congr rfl fun v _ => ?_
  have hsum : ∑ w : κ → α, ∏ j, noiseKernel π ρ (x (Sum.inr j)) (w j) = 1 := by
    rw [← Fintype.prod_sum fun j b => noiseKernel π ρ (x (Sum.inr j)) b]
    simp [sum_noiseKernel]
  calc ∑ w : κ → α, (∏ i, noiseKernel π ρ (x (Sum.inl i)) (v i)) *
        (∏ j, noiseKernel π ρ (x (Sum.inr j)) (w j)) * g v
      = (∏ i, noiseKernel π ρ (x (Sum.inl i)) (v i)) * g v *
          ∑ w : κ → α, ∏ j, noiseKernel π ρ (x (Sum.inr j)) (w j) := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    _ = _ := by rw [hsum, mul_one]; rfl

omit [DecidableEq ι] in
/-- Padding does not change the stability. -/
lemma stab_sumInl {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ] (π : FinProb α)
    (ρ : ℝ) (g : (ι → α) → ℝ) :
    stab π ρ (fun y : ι ⊕ κ → α => g (y ∘ Sum.inl)) = stab π ρ g := by
  unfold stab
  simp only [noiseOp_sumInl]
  exact π.expect_sumInl (κ := κ) fun y => g y * noiseOp π ρ g y

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Hoeffding -/
/-
# Hoeffding's lemma for a Bernoulli random variable

The real inequality `(1 - q) e^{tq} + q e^{t(q-1)} ≤ e^{t²/8}` for `q ∈ [0, 1]`, obtained from
Mathlib's Hoeffding lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) applied to the
two-point measure `(1 - q) δ₀ + q δ₁`.
-/

section

open MeasureTheory ProbabilityTheory

namespace RestrictedPolynomials

lemma integral_twoPoint {c₀ c₁ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (f : ℝ → ℝ) :
    ∫ ω, f ω ∂(ENNReal.ofReal c₀ • Measure.dirac 0 + ENNReal.ofReal c₁ • Measure.dirac 1) =
      c₀ * f 0 + c₁ * f 1 := by
  have hi0 : Integrable f (ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal c₁ • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal h₁]
  simp [smul_eq_mul]

/-- **Hoeffding's lemma** for a Bernoulli variable. -/
lemma hoeffding_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    (1 - q) * Real.exp (t * q) + q * Real.exp (t * (q - 1)) ≤ Real.exp (t ^ 2 / 8) := by
  set μ : Measure ℝ :=
    ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1 with hμ
  have : IsProbabilityMeasure μ := ⟨by
    simp only [hμ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hq0]
    simp⟩
  have hb : ∀ᵐ ω ∂μ, (id ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hμ, ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      simp
  have hsub := hasSubgaussianMGF_of_mem_Icc (X := id) (μ := μ) aemeasurable_id hb
  have hmean : μ[id] = q := by
    rw [hμ, integral_twoPoint (by linarith) hq0]
    simp
  have hmgf := hsub.mgf_le (-t)
  rw [hmean] at hmgf
  unfold mgf at hmgf
  rw [hμ, integral_twoPoint (by linarith) hq0] at hmgf
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : ℝ) := by
    simp only [sub_zero, nnnorm_one]
    push_cast
    norm_num
  rw [hc] at hmgf
  convert hmgf using 2
  · simp only [id, zero_sub]
    ring_nf
  · simp only [id]
    ring_nf
  · ring_nf

end RestrictedPolynomials

end


section

/- Source module RestrictedPolynomials.Restriction -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Random restrictions (Lemma 6.2)

A random set `S` of free coordinates, containing each coordinate independently with
probability `1/d`, is modelled by a sample `s` of the product measure `Bernoulli(1/d)^{⊗ι}`,
with `S = {i : s i = true}`.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Bernoulli distribution on `Bool` with `ℙ(true) = q`. -/
def bernoulli (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FinProb Bool where
  prob b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [h0, h1]
  sum_eq_one := by simp

/-- The set `{i : s i = true}`. -/
def trueSet (s : ι → Bool) : Finset ι := univ.filter fun i => s i = true

omit [DecidableEq ι] in
lemma card_trueSet (s : ι → Bool) :
    ((trueSet s).card : ℝ) = ∑ i, if s i = true then (1 : ℝ) else 0 := by
  simp only [trueSet, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/- ### The size of the random set -/

/-- Hoeffding's inequality for the lower tail of `|S|`. -/
lemma bernoulli_lower_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hn : 0 < Fintype.card ι) :
    ((bernoulli q h0 h1).pi ι).expect
        (fun s => if ((trueSet s).card : ℝ) ≤ Fintype.card ι * q - a then 1 else 0) ≤
      Real.exp (-2 * a ^ 2 / Fintype.card ι) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hnpos : 0 < n := by simp [hn_def, hn]
  set t : ℝ := 4 * a / n with ht
  have ht0 : 0 ≤ t := by positivity
  -- the indicator is dominated by an exponential
  have hdom : ∀ s : ι → Bool,
      (if ((trueSet s).card : ℝ) ≤ n * q - a then (1 : ℝ) else 0) ≤
        Real.exp (-t * a) * ∏ i, Real.exp (t * (q - if s i = true then 1 else 0)) := by
    intro s
    rw [← Real.exp_sum, ← Real.exp_add]
    have hsum : ∑ i, t * (q - if s i = true then (1 : ℝ) else 0) =
        t * (n * q - (trueSet s).card) := by
      rw [← mul_sum, sum_sub_distrib, card_trueSet]
      simp [hn_def, mul_comm]
    rw [hsum]
    split_ifs with h
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by nlinarith)
    · exact (Real.exp_pos _).le
  have hH := hoeffding_bernoulli h0 h1 t
  calc ((bernoulli q h0 h1).pi ι).expect
        (fun s => if ((trueSet s).card : ℝ) ≤ n * q - a then 1 else 0)
      ≤ ((bernoulli q h0 h1).pi ι).expect
          (fun s => Real.exp (-t * a) * ∏ i, Real.exp (t * (q - if s i = true then 1 else 0))) :=
        FinProb.expect_mono _ hdom
    _ = Real.exp (-t * a) *
          ∏ _i : ι, ((1 - q) * Real.exp (t * q) + q * Real.exp (t * (q - 1))) := by
        rw [FinProb.expect_const_mul]
        congr 1
        refine (FinProb.expect_pi_prod _
          (fun _ b => Real.exp (t * (q - if b = true then 1 else 0)))).trans ?_
        refine prod_congr rfl fun i _ => ?_
        simp only [FinProb.expect, bernoulli, Fintype.sum_bool, ite_true]
        simp
        ring_nf
    _ ≤ Real.exp (-t * a) * ∏ _i : ι, Real.exp (t ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => ?_) fun i _ => hH)
          (Real.exp_pos _).le
        have := Real.exp_pos (t * q)
        have := Real.exp_pos (t * (q - 1))
        nlinarith
    _ = Real.exp (-t * a + n * (t ^ 2 / 8)) := by
        rw [prod_const, ← Real.exp_nat_mul, ← Real.exp_add, card_univ]
    _ = Real.exp (-2 * a ^ 2 / n) := by
        congr 1
        rw [ht]
        field_simp
        ring

omit [DecidableEq ι] in
/-- With `q = 1/d`, the set `S` has fewer than `n/(2d)` elements with probability at most
`exp(-n/(2d²))`. -/
lemma small_set_prob (d : ℕ) (hd : 1 ≤ d) [DecidableEq ι] :
    ((bernoulli (1 / d) (by positivity) (by
        rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd)).pi ι).expect
        (fun s => if ((trueSet s).card : ℝ) < Fintype.card ι / (2 * d) then 1 else 0) ≤
      Real.exp (-(Fintype.card ι : ℝ) / (2 * d ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · refine (FinProb.expect_le_const _ fun s => ?_).trans (Real.exp_pos _).le
    rw [if_neg]
    simp [hn]
  refine ((FinProb.expect_mono _ fun s => ?_).trans
    (bernoulli_lower_tail _ _ (a := Fintype.card ι / (2 * d)) (by positivity) hn)).trans
    (le_of_eq ?_)
  · split_ifs with h1 h2
    · rfl
    · exfalso; apply h2
      have : (Fintype.card ι : ℝ) * (1 / d) - Fintype.card ι / (2 * d) =
          Fintype.card ι / (2 * d) := by field_simp; ring
      linarith
    · exact zero_le_one
    · rfl
  · congr 1
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    field_simp

/- ### An elementary inequality -/

/-- `(1 - 1/d)^m ≥ 1/4` for `m ≤ d` and `d ≥ 2`. -/
lemma one_sub_inv_pow_ge {d m : ℕ} (hd : 2 ≤ d) (hm : m ≤ d) : 1 / 4 ≤ (1 - 1 / (d : ℝ)) ^ m := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hq1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  refine le_trans ?_ (pow_le_pow_of_le_one hq0 hq1 hm)
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | h4
  · norm_num
  · norm_num
  · have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast h4
    have hpos : 0 < 1 - 1 / (d : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    -- `log(1 - 1/d) ≥ -1/(d-1)`
    have hlog : -1 / ((d : ℝ) - 1) ≤ Real.log (1 - 1 / d) := by
      have := Real.one_sub_inv_le_log_of_pos hpos
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      have hdne : (d : ℝ) ≠ 0 := by linarith
      have heq : 1 - (1 - 1 / (d : ℝ))⁻¹ = -1 / ((d : ℝ) - 1) := by
        rw [show (1 - 1 / (d : ℝ)) = ((d : ℝ) - 1) / d by field_simp, inv_div]
        field_simp
        ring
      linarith
    have hexp : Real.exp (-(4 / 3)) ≤ (1 - 1 / (d : ℝ)) ^ d := by
      rw [← Real.exp_log (pow_pos hpos d), Real.log_pow, Real.exp_le_exp]
      have h1 : (d : ℝ) * (-1 / ((d : ℝ) - 1)) ≥ -(4 / 3) := by
        rw [ge_iff_le, mul_div_assoc', le_div_iff₀ (by linarith)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ d by linarith)]
    have h4 : (1 : ℝ) / 4 ≤ Real.exp (-(4 / 3)) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have : (4 : ℝ) / 3 ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_gt_d9
        push_cast
        linarith
      calc Real.exp (4 / 3) ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 this
        _ = 4 := Real.exp_log (by norm_num)
    linarith

/- ### The second moment of a random restriction -/

omit [DecidableEq α] in
/-- `𝔼_S 𝔼_u (𝔼(f | x_{Sᶜ} = u_{Sᶜ}))² = ∑_{S'} (1 - q)^{|S'|} ‖f^{=S'}‖₂²`. -/
lemma second_moment {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (π : FinProb α) (f : (ι → α) → ℝ) :
    ((bernoulli q h0 h1).pi ι).expect
        (fun s => (π.pi ι).expect fun u => condExp π (trueSet s)ᶜ f u ^ 2) =
      ∑ S' : Finset ι, (1 - q) ^ S'.card * (π.pi ι).expect fun x => esPart π S' f x ^ 2 := by
  have hs : ∀ s : ι → Bool, ((π.pi ι).expect fun u => condExp π (trueSet s)ᶜ f u ^ 2) =
      ∑ S' : Finset ι, (∏ i ∈ S', if s i = true then (0 : ℝ) else 1) *
        (π.pi ι).expect fun x => esPart π S' f x ^ 2 := by
    intro s
    rw [expect_condExp_sq]
    rw [← sum_filter_add_sum_filter_not univ fun S' : Finset ι => S' ⊆ (trueSet s)ᶜ]
    have hzero : ∑ S' with ¬ S' ⊆ (trueSet s)ᶜ, (∏ i ∈ S', if s i = true then (0 : ℝ) else 1) *
        (π.pi ι).expect (fun x => esPart π S' f x ^ 2) = 0 := by
      refine sum_eq_zero fun S' hS' => ?_
      simp only [mem_filter, mem_univ, true_and] at hS'
      obtain ⟨i, hi, hic⟩ := not_subset.1 hS'
      have : s i = true := by simpa [trueSet] using hic
      rw [prod_eq_zero hi (by simp [this]), zero_mul]
    rw [hzero, add_zero]
    refine sum_congr (ext fun S' => by simp) fun S' hS' => ?_
    simp only [mem_filter, mem_univ, true_and] at hS'
    rw [prod_eq_one, one_mul]
    intro i hi
    have := hS' hi
    simp only [trueSet, mem_compl, mem_filter, mem_univ, true_and] at this
    simp [this]
  simp only [hs, FinProb.expect_sum, FinProb.expect_mul_const]
  refine sum_congr rfl fun S' _ => ?_
  congr 1
  have hprod : ∀ s : ι → Bool, (∏ i ∈ S', if s i = true then (0 : ℝ) else 1) =
      ∏ i, (fun i (b : Bool) => if i ∈ S' then (if b = true then (0 : ℝ) else 1) else 1) i (s i) := by
    intro s
    rw [← prod_filter_mul_prod_filter_not univ (fun i : ι => i ∈ S'), prod_eq_one (s := univ.filter (fun i : ι => i ∉ S'))
      (fun i hi => by simp [(mem_filter.1 hi).2]), mul_one]
    exact prod_congr (ext fun i => by simp) fun i hi => by simp [(mem_filter.1 hi).2]
  rw [FinProb.expect_congr _ hprod]
  refine (FinProb.expect_pi_prod (ι := ι) (bernoulli q h0 h1)
    (fun i (b : Bool) => if i ∈ S' then (if b = true then (0 : ℝ) else 1) else 1)).trans ?_
  rw [← prod_filter_mul_prod_filter_not univ (fun i : ι => i ∈ S')]
  rw [prod_eq_one (s := univ.filter (fun i : ι => i ∉ S')) (fun i hi => by
    simp [(mem_filter.1 hi).2, FinProb.expect_const]), mul_one]
  rw [show univ.filter (fun i : ι => i ∈ S') = S' from ext fun i => by simp]
  rw [prod_congr rfl fun i hi => (show (bernoulli q h0 h1).expect
      (fun b => if i ∈ S' then (if b = true then (0 : ℝ) else 1) else 1) = 1 - q by
        simp [hi, FinProb.expect, bernoulli]), prod_const]

/- ### Lemma 6.2 -/

omit [DecidableEq α] in
/-- **Lemma 6.2** (random restriction). -/
theorem restriction_lemma (π : FinProb α) (f : (ι → α) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (d : ℕ) (hd : 2 ≤ d) (β : ℝ)
    (hβ : β ≤ lowDegWeight π d fun x => f x - (π.pi ι).expect f)
    (hβn : 16 * Real.exp (-(Fintype.card ι : ℝ) / (2 * d ^ 2)) ≤ β) :
    ∃ S : Finset ι, (Fintype.card ι : ℝ) / (2 * d) ≤ S.card ∧ ∃ u : ι → α,
      (π.pi ι).expect f + β / 16 ≤ (π.pi S).expect fun v => f (FinProb.extend S v u) := by
  set a := (π.pi ι).expect f with ha
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq0 : 0 ≤ 1 / (d : ℝ) := by positivity
  have hq1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact_mod_cast (show 1 ≤ d by omega)
  set B := bernoulli (1 / d) hq0 hq1 with hB
  set Z : (ι → Bool) → (ι → α) → ℝ := fun s u => condExp π (trueSet s)ᶜ f u with hZ
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβn
  have ha0 : 0 ≤ a := (π.pi ι).expect_nonneg fun x => by rcases hf x with h | h <;> simp [h]
  have ha1 : a ≤ 1 := (π.pi ι).expect_le_const fun x => by rcases hf x with h | h <;> simp [h]
  have hZ0 : ∀ s u, 0 ≤ Z s u := fun s u =>
    (π.pi ι).expect_nonneg fun y => by rcases hf ((trueSet s)ᶜ.piecewise u y) with h | h <;> simp [h]
  have hZ1 : ∀ s u, Z s u ≤ 1 := fun s u =>
    (π.pi ι).expect_le_const fun y => by rcases hf ((trueSet s)ᶜ.piecewise u y) with h | h <;> simp [h]
  -- the second moment is at least `a² + β/4`
  set w : Finset ι → ℝ := fun S => (π.pi ι).expect fun x => esPart π S f x ^ 2 with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => (π.pi ι).expect_nonneg fun x => sq_nonneg _
  have hwe : w ∅ = a ^ 2 := by simp [hw, esPart_empty, ha]
  have hlow : lowDegWeight π d (fun x => f x - a) =
      ∑ S with S.card ≤ d, if S = ∅ then 0 else w S := by
    unfold lowDegWeight
    refine sum_congr rfl fun S _ => ?_
    simp only [esPart_sub_const]
    split_ifs with hS
    · subst hS; simp [esPart_empty, ha]
    · simp [hw]
  have hmoment : a ^ 2 + β / 4 ≤
      (B.pi ι).expect fun s => (π.pi ι).expect fun u => Z s u ^ 2 := by
    rw [second_moment]
    have hpt : ∀ S : Finset ι, (if S = ∅ then w S else 0) +
        (if S.card ≤ d then (if S = ∅ then 0 else w S) / 4 else 0) ≤
          (1 - 1 / (d : ℝ)) ^ S.card * w S := by
      intro S
      by_cases hS : S = ∅
      · subst hS; simp
      · simp only [hS, ite_false, zero_add]
        split_ifs with hc
        · exact le_trans (by linarith [hw0 S]) (mul_le_mul_of_nonneg_right
            (one_sub_inv_pow_ge hd hc) (hw0 S))
        · exact mul_nonneg (pow_nonneg (by linarith [hq1]) _) (hw0 S)
    refine le_trans ?_ (sum_le_sum fun S _ => hpt S)
    rw [sum_add_distrib, sum_ite_eq' univ (∅ : Finset ι), if_pos (mem_univ _), hwe,
      ← sum_filter, ← sum_div, ← hlow]
    linarith
  -- the good event `G = {Z² ≥ a² + β/8}` has probability at least `β/8`
  set G : (ι → Bool) → (ι → α) → ℝ :=
    fun s u => if a ^ 2 + β / 8 ≤ Z s u ^ 2 then 1 else 0 with hG
  have hG01 : ∀ s u, 0 ≤ G s u ∧ G s u ≤ 1 := fun s u => by
    simp only [hG]; split_ifs <;> norm_num
  set PG := (B.pi ι).expect fun s => (π.pi ι).expect fun u => G s u with hPG
  have hPG0 : 0 ≤ PG := (B.pi ι).expect_nonneg fun s =>
    (π.pi ι).expect_nonneg fun u => (hG01 s u).1
  have hZG : ∀ s u, Z s u ^ 2 ≤ G s u + (a ^ 2 + β / 8) * (1 - G s u) := by
    intro s u
    simp only [hG]
    split_ifs with h
    · nlinarith [hZ0 s u, hZ1 s u]
    · linarith [not_le.mp h]
  have hPGlb : β / 8 ≤ PG := by
    have h1 : ((B.pi ι).expect fun s => (π.pi ι).expect fun u => Z s u ^ 2) ≤
        PG + (a ^ 2 + β / 8) * (1 - PG) := by
      calc ((B.pi ι).expect fun s => (π.pi ι).expect fun u => Z s u ^ 2)
          ≤ (B.pi ι).expect fun s => (π.pi ι).expect fun u =>
              G s u + (a ^ 2 + β / 8) * (1 - G s u) :=
            (B.pi ι).expect_mono fun s => (π.pi ι).expect_mono fun u => hZG s u
        _ = PG + (a ^ 2 + β / 8) * (1 - PG) := by
            simp only [FinProb.expect_add, FinProb.expect_const_mul, FinProb.expect_sub,
              FinProb.expect_const]
            rw [← hPG]
    have hc : 0 ≤ (a ^ 2 + β / 8) * PG := mul_nonneg (by positivity) hPG0
    nlinarith
  -- the small-set event has probability at most `β/16`
  set Bc : (ι → Bool) → ℝ :=
    fun s => if ((trueSet s).card : ℝ) < Fintype.card ι / (2 * d) then 1 else 0 with hBc
  have hPBc : (B.pi ι).expect Bc ≤ β / 16 := by
    have := small_set_prob (ι := ι) d (by omega)
    rw [hB]
    linarith
  -- so the joint event has positive probability
  have hjoint : 0 < (B.pi ι).expect fun s => (π.pi ι).expect fun u => G s u * (1 - Bc s) := by
    have hpt : ∀ s u, G s u - Bc s ≤ G s u * (1 - Bc s) := by
      intro s u
      have := hG01 s u
      simp only [hBc]; split_ifs <;> nlinarith
    have := (B.pi ι).expect_mono fun s => (π.pi ι).expect_mono fun u => hpt s u
    simp only [FinProb.expect_sub, FinProb.expect_const] at this
    rw [← hPG] at this
    have hBc' : ((B.pi ι).expect fun s => (π.pi ι).expect fun _ : ι → α => Bc s) =
        (B.pi ι).expect Bc := by simp
    linarith
  obtain ⟨s, hs⟩ := (B.pi ι).exists_pos_of_expect_pos hjoint
  obtain ⟨u, hu⟩ := (π.pi ι).exists_pos_of_expect_pos hs
  have hGs : a ^ 2 + β / 8 ≤ Z s u ^ 2 := by
    by_contra h; simp [hG, h] at hu
  have hBs : (Fintype.card ι : ℝ) / (2 * d) ≤ (trueSet s).card := by
    by_contra! h; simp [hBc, h] at hu
  refine ⟨trueSet s, hBs, u, ?_⟩
  -- `Z ≥ a + β/16`
  have hZbig : a + β / 16 ≤ Z s u := by
    have hZs0 := hZ0 s u
    have hZs1 := hZ1 s u
    by_contra! h
    have h1 : Z s u ^ 2 < (a + β / 16) ^ 2 := pow_lt_pow_left₀ h hZs0 two_ne_zero
    have h2 : a ^ 2 + β / 8 ≤ 1 := le_trans hGs (by nlinarith)
    have h3 : β / 8 * 1 < β / 8 * (a + β / 32) := by nlinarith
    have h4 : 1 < a + β / 32 := lt_of_mul_lt_mul_left h3 (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (show (0 : ℝ) ≤ 3 - a by linarith)]
  have hrestr : Z s u = (π.pi (trueSet s)).expect fun v => f (FinProb.extend (trueSet s) v u) := by
    rw [← FinProb.expect_piecewise_eq_expect_extend]
    refine (π.pi ι).expect_congr fun y => ?_
    congr 1
    ext i; by_cases hi : i ∈ trueSet s <;> simp [hi]
  rw [← hrestr]
  exact hZbig

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.CNoiseOp -/
/-
# Frozen definition: the complex noise operator

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The noise operator `N_ρ = N_ρ^{⊗ι}` on complex-valued functions:
`N_ρ f(x) = 𝔼_{y ∼_ρ x} f(y)`, the noise being applied independently in each coordinate.
The source domain is `0 ≤ ρ ≤ 1`; for other real `ρ` the same formula is evaluated and has no
source meaning. -/
def cnoiseOp (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  ∑ y, ((∏ i, noiseKernel π ρ (x i) (y i) : ℝ) : ℂ) * f y

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.Frozen.CStab -/
/-
# Frozen definition: complex stability

This file holds exactly one declaration. Its statement was fixed and approved by the author
before any proof work, and has not changed since.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stability `Stab_ρ(f) = ⟨f, N_ρ f⟩_{L²(π^{⊗ι})} = 𝔼_x f(x) · conj(N_ρ f(x))` of a
complex-valued `f`. The source domain is `0 ≤ ρ ≤ 1`; for other real `ρ` the same formula is
evaluated and has no source meaning. -/
def cstab (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) : ℂ :=
  (π.pi ι).cexpect fun x => f x * star (cnoiseOp π ρ f x)

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.TrackB.StabComplex -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Track B, file 1: complex stability and the Efron–Stein decomposition

Sources: CSP_7 (`kcsp.tex`) l. 322, 445-447, 501; paper IV (`writeup_stability.tex`) l. 356-357,
478-484, 490-509, 528-529. Covered statements:

* the paper `def:stability#efron-stein-properties`: `cesPart`, `sum_cesPart`, `cesPart_empty`,
  `cstab_eq_sum_cl2sq_cesPart`, `cstab_im_eq_zero`, `cstab_nonneg`, `cstab_mono`,
  `re_cstab_le_cl2sq`, `cl2sq_cnoiseOp`, `cstab_log_convex`;
* the paper `definition-efron-stein` and `definition-efron-stein#noise-operator-formula`:
  `ccondExp`, `cesPart`, `cnoiseOp_eq_sum_cesPart`;
* the paper `t-inverse#padding-removes-large-n`: `padding_removes_large_n`.

Auxiliary lemmas (not conclusions of paper statements; they feed the padding bridge and the
tensor-power obligations of the paper's `t-inverse#near-one-regime`): `norm_cexpect_sq_le_re_cstab`, `cstab_sumInl`,
`cstab_equiv`, `cexpect_pi_sumInl`, `cexpect_pi_joint_sumInl`, `tensorPow` and its lemmas.

The complex objects `cnoiseOp`, `cstab` are the frozen definitions; the real library
(`EfronStein`, `Stability`) is applied to `Re f` and `Im f`. Helper names live in
`RestrictedPolynomials.TrackB`.
-/

section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section W1

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- complex L² norm squared -/
def cl2sq (π : FinProb α) (f : (ι → α) → ℂ) : ℝ := (π.pi ι).expect fun x => ‖f x‖ ^ 2

/-- complex conditional expectation (source L501) -/
def ccondExp (π : FinProb α) (T : Finset ι) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  (π.pi ι).cexpect fun y => f (T.piecewise x y)

/-- complex Efron-Stein component, the explicit formula of the source (paper L501) -/
def cesPart (π : FinProb α) (S : Finset ι) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  ∑ T ∈ S.powerset, ((-1 : ℂ)) ^ (S.card - T.card) * ccondExp π T f x

/- ### Real and imaginary parts -/

omit [DecidableEq α] [DecidableEq ι] in
lemma cexpect_eq_re_add_im {β : Type*} [Fintype β] (π : FinProb β) (g : β → ℂ) :
    π.cexpect g = (π.expect (fun a => (g a).re) : ℂ) + (π.expect (fun a => (g a).im) : ℂ) *
      Complex.I := by
  simp only [FinProb.cexpect, FinProb.expect, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply Complex.ext <;> simp

lemma cnoiseOp_eq_re_add_im (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) :
    cnoiseOp π ρ f x = (noiseOp π ρ (fun y => (f y).re) x : ℂ)
      + (noiseOp π ρ (fun y => (f y).im) x : ℂ) * Complex.I := by
  simp only [cnoiseOp, noiseOp, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  generalize (∏ i, noiseKernel π ρ (x i) (y i)) = K
  apply Complex.ext <;> simp

lemma ccondExp_eq (π : FinProb α) (T : Finset ι) (f : (ι → α) → ℂ) (x : ι → α) :
    ccondExp π T f x = (condExp π T (fun y => (f y).re) x : ℂ)
      + (condExp π T (fun y => (f y).im) x : ℂ) * Complex.I :=
  cexpect_eq_re_add_im _ _

lemma cesPart_eq (π : FinProb α) (S : Finset ι) (f : (ι → α) → ℂ) (x : ι → α) :
    cesPart π S f x = (esPart π S (fun y => (f y).re) x : ℂ)
      + (esPart π S (fun y => (f y).im) x : ℂ) * Complex.I := by
  unfold cesPart esPart
  simp only [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [ccondExp_eq]
  push_cast
  ring

lemma sum_cesPart (π : FinProb α) (f : (ι → α) → ℂ) (x : ι → α) :
    ∑ S : Finset ι, cesPart π S f x = f x := by
  simp only [cesPart_eq, Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Finset.sum_mul,
    sum_esPart]
  exact Complex.re_add_im _

lemma cesPart_empty (π : FinProb α) (f : (ι → α) → ℂ) (x : ι → α) :
    cesPart π ∅ f x = (π.pi ι).cexpect f := by
  rw [cesPart_eq, cexpect_eq_re_add_im, esPart_empty, esPart_empty]

lemma cnoiseOp_eq_sum_cesPart (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) (x : ι → α) :
    cnoiseOp π ρ f x = ∑ S : Finset ι, ((ρ ^ S.card : ℝ) : ℂ) * cesPart π S f x := by
  rw [cnoiseOp_eq_re_add_im, noiseOp_eq, noiseOp_eq]
  simp only [cesPart_eq, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  push_cast
  ring

/-- Self-adjointness of the real noise operator. -/
lemma expect_mul_noiseOp_comm (π : FinProb α) (ρ : ℝ) (a b : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => b x * noiseOp π ρ a x) =
      (π.pi ι).expect (fun x => a x * noiseOp π ρ b x) := by
  simp only [noiseOp_eq, mul_sum, FinProb.expect_sum]
  refine sum_congr rfl fun S _ => ?_
  have h : ∀ (u v : (ι → α) → ℝ), (π.pi ι).expect (fun x => u x * (ρ ^ S.card * esPart π S v x))
      = ρ ^ S.card * (π.pi ι).expect (fun x => esPart π S u x * esPart π S v x) := by
    intro u v
    rw [show (fun x => u x * (ρ ^ S.card * esPart π S v x))
        = fun x => ρ ^ S.card * (u x * esPart π S v x) from funext fun x => by ring,
      FinProb.expect_const_mul, expect_mul_esPart]
  rw [h, h]
  congr 1
  exact (π.pi ι).expect_congr fun x => mul_comm _ _

/-- The weight `‖f^{=S}‖₂²` of a complex function, as the sum of those of its real and
imaginary parts. -/
def cw (π : FinProb α) (S : Finset ι) (f : (ι → α) → ℂ) : ℝ :=
  (π.pi ι).expect (fun x => esPart π S (fun y => (f y).re) x ^ 2) +
    (π.pi ι).expect (fun x => esPart π S (fun y => (f y).im) x ^ 2)

lemma cw_nonneg (π : FinProb α) (S : Finset ι) (f : (ι → α) → ℂ) : 0 ≤ cw π S f :=
  add_nonneg ((π.pi ι).expect_nonneg fun _ => sq_nonneg _)
    ((π.pi ι).expect_nonneg fun _ => sq_nonneg _)

lemma cstab_eq_re_add_im (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) :
    cstab π ρ f = ((stab π ρ (fun y => (f y).re) + stab π ρ (fun y => (f y).im) : ℝ) : ℂ) := by
  unfold cstab stab
  rw [cexpect_eq_re_add_im]
  have hre : ∀ x, (f x * star (cnoiseOp π ρ f x)).re =
      (f x).re * noiseOp π ρ (fun y => (f y).re) x
        + (f x).im * noiseOp π ρ (fun y => (f y).im) x := by
    intro x
    rw [cnoiseOp_eq_re_add_im]
    simp
  have him : ∀ x, (f x * star (cnoiseOp π ρ f x)).im =
      (f x).im * noiseOp π ρ (fun y => (f y).re) x
        - (f x).re * noiseOp π ρ (fun y => (f y).im) x := by
    intro x
    rw [cnoiseOp_eq_re_add_im]
    simp
    ring
  simp only [hre, him, FinProb.expect_add, FinProb.expect_sub]
  rw [expect_mul_noiseOp_comm π ρ (fun y => (f y).re) (fun y => (f y).im), sub_self]
  push_cast
  simp

lemma cstab_im_eq_zero (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) : (cstab π ρ f).im = 0 := by
  rw [cstab_eq_re_add_im]
  exact Complex.ofReal_im _

lemma re_cstab_eq (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) :
    (cstab π ρ f).re = ∑ S : Finset ι, ρ ^ S.card * cw π S f := by
  rw [cstab_eq_re_add_im, Complex.ofReal_re, stab_eq, stab_eq, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  unfold cw
  ring

lemma cstab_eq_ofReal_re (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) :
    cstab π ρ f = ((cstab π ρ f).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [cstab_im_eq_zero]; simp

lemma cstab_eq_sum_cl2sq_cesPart (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) :
    cstab π ρ f = ((∑ S : Finset ι, ρ ^ S.card * cl2sq π (cesPart π S f) : ℝ) : ℂ) := by
  have h : ∑ S : Finset ι, ρ ^ S.card * cw π S f =
      ∑ S : Finset ι, ρ ^ S.card * cl2sq π (cesPart π S f) := by
    refine sum_congr rfl fun S _ => ?_
    congr 1
    unfold cw cl2sq
    rw [← FinProb.expect_add]
    refine (π.pi ι).expect_congr fun x => ?_
    rw [cesPart_eq, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [cstab_eq_ofReal_re π ρ f, re_cstab_eq, h]

open scoped ComplexOrder in
lemma cstab_nonneg (π : FinProb α) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : (ι → α) → ℂ) : 0 ≤ cstab π ρ f := by
  rw [cstab_eq_ofReal_re, Complex.zero_le_real, re_cstab_eq]
  exact sum_nonneg fun S _ => mul_nonneg (pow_nonneg hρ _) (cw_nonneg π S f)

open scoped ComplexOrder in
lemma cstab_mono (π : FinProb α) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') (f : (ι → α) → ℂ) :
    cstab π ρ f ≤ cstab π ρ' f := by
  rw [cstab_eq_ofReal_re π ρ, cstab_eq_ofReal_re π ρ', Complex.real_le_real, re_cstab_eq,
    re_cstab_eq]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h _)
    (cw_nonneg π S f)

lemma norm_cexpect_sq_le_re_cstab (π : FinProb α) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : (ι → α) → ℂ) :
    ‖(π.pi ι).cexpect f‖ ^ 2 ≤ (cstab π ρ f).re := by
  rw [re_cstab_eq]
  refine le_trans ?_ (single_le_sum (f := fun S : Finset ι => ρ ^ S.card * cw π S f)
    (fun S _ => mul_nonneg (pow_nonneg hρ _) (cw_nonneg π S f)) (mem_univ (∅ : Finset ι)))
  simp only [card_empty, pow_zero, one_mul, cw, esPart_empty]
  rw [cexpect_eq_re_add_im, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 : (π.pi ι).expect (fun x => (π.pi ι).expect (fun y => (f y).re) ^ 2)
      = (π.pi ι).expect (fun y => (f y).re) ^ 2 := by simp
  have h2 : (π.pi ι).expect (fun x => (π.pi ι).expect (fun y => (f y).im) ^ 2)
      = (π.pi ι).expect (fun y => (f y).im) ^ 2 := by simp
  rw [h1, h2]

lemma cl2sq_eq_sum_cw (π : FinProb α) (f : (ι → α) → ℂ) :
    cl2sq π f = ∑ S : Finset ι, cw π S f := by
  unfold cl2sq cw
  rw [sum_add_distrib, ← expect_sq_eq_sum, ← expect_sq_eq_sum, ← FinProb.expect_add]
  refine (π.pi ι).expect_congr fun x => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma re_cstab_le_cl2sq (π : FinProb α) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : (ι → α) → ℂ) :
    (cstab π ρ f).re ≤ cl2sq π f := by
  rw [re_cstab_eq, cl2sq_eq_sum_cw]
  exact sum_le_sum fun S _ => mul_le_of_le_one_left (cw_nonneg π S f)
    (pow_le_one₀ h0 h1)

/-- The real noise operator multiplies the `S`-weight by `ρ^{2|S|}` in `L²`. -/
lemma expect_noiseOp_sq (π : FinProb α) (ρ : ℝ) (g : (ι → α) → ℝ) :
    (π.pi ι).expect (fun x => noiseOp π ρ g x ^ 2) =
      ∑ S : Finset ι, (ρ ^ 2) ^ S.card * (π.pi ι).expect (fun x => esPart π S g x ^ 2) := by
  simp only [noiseOp_eq, sq, sum_mul_sum, FinProb.expect_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single S]
  · rw [show (fun x => ρ ^ S.card * esPart π S g x * (ρ ^ S.card * esPart π S g x))
        = fun x => (ρ ^ 2) ^ S.card * (esPart π S g x * esPart π S g x) from
        funext fun x => by rw [← pow_mul, mul_comm 2, pow_mul]; ring,
      FinProb.expect_const_mul]
    simp [sq]
  · intro S' _ hS'
    rw [show (fun x => ρ ^ S.card * esPart π S g x * (ρ ^ S'.card * esPart π S' g x))
        = fun x => (ρ ^ S.card * ρ ^ S'.card) * (esPart π S g x * esPart π S' g x) from
        funext fun x => by ring,
      FinProb.expect_const_mul, expect_esPart_mul_esPart π (Ne.symm hS'), mul_zero]
  · intro h; exact absurd (mem_univ S) h

/-- `‖N_ρ f‖₂² = Stab_{ρ²}(f)`. -/
lemma cl2sq_cnoiseOp (π : FinProb α) {ρ : ℝ} (h0 : 0 ≤ ρ) (f : (ι → α) → ℂ) :
    cl2sq π (cnoiseOp π ρ f) = (cstab π (ρ ^ 2) f).re := by
  have h : ∀ x, ‖cnoiseOp π ρ f x‖ ^ 2 =
      noiseOp π ρ (fun y => (f y).re) x ^ 2 + noiseOp π ρ (fun y => (f y).im) x ^ 2 := by
    intro x
    rw [cnoiseOp_eq_re_add_im, Complex.sq_norm, Complex.normSq_add_mul_I]
  unfold cl2sq
  simp only [h, FinProb.expect_add, expect_noiseOp_sq, re_cstab_eq, cw, mul_add, sum_add_distrib]

/-- Jensen with total weight at most `1`. -/
lemma rpow_sum_le_sum_rpow {κ : Type*} (s : Finset κ) (w x : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ 1) (hx : ∀ i ∈ s, 0 ≤ x i) {t : ℝ} (ht : 1 ≤ t) :
    (∑ i ∈ s, w i * x i) ^ t ≤ ∑ i ∈ s, w i * x i ^ t := by
  set W := ∑ i ∈ s, w i with hWdef
  have hW0 : 0 ≤ W := sum_nonneg hw
  rcases hW0.eq_or_lt with hW0 | hWpos
  · have : ∀ i ∈ s, w i = 0 := (sum_eq_zero_iff_of_nonneg hw).1 hW0.symm
    rw [sum_eq_zero fun i hi => by rw [this i hi, zero_mul],
      sum_eq_zero fun i hi => by rw [this i hi, zero_mul], Real.zero_rpow (by linarith)]
  · have hnorm : ∑ i ∈ s, w i / W = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hWpos.ne'
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / W) x
      (fun i hi => div_nonneg (hw i hi) hW0) hnorm hx ht
    have e1 : ∑ i ∈ s, w i * x i = W * ∑ i ∈ s, w i / W * x i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; field_simp
    have e2 : ∑ i ∈ s, w i * x i ^ t = W * ∑ i ∈ s, w i / W * x i ^ t := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; field_simp
    rw [e1, e2, Real.mul_rpow hW0 (sum_nonneg fun i hi =>
      mul_nonneg (div_nonneg (hw i hi) hW0) (hx i hi))]
    have hWt : W ^ t ≤ W := by
      calc W ^ t = W ^ (t - 1) * W := by
            rw [← Real.rpow_add_one hWpos.ne']; ring_nf
        _ ≤ 1 * W := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hW0 hW (by linarith)) hW0
        _ = W := one_mul _
    exact le_trans (mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hW0 _))
      (mul_le_mul_of_nonneg_right hWt (sum_nonneg fun i hi =>
        mul_nonneg (div_nonneg (hw i hi) hW0) (Real.rpow_nonneg (hx i hi) _)))

lemma cstab_log_convex (π : FinProb α) {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (ht : 1 ≤ t)
    (f : (ι → α) → ℂ) (hf : cl2sq π f ≤ 1) :
    ((cstab π ρ f).re) ^ t ≤ (cstab π (ρ ^ t) f).re := by
  rw [re_cstab_eq, re_cstab_eq]
  have hpow : ∀ S : Finset ι, (ρ ^ t) ^ S.card = (ρ ^ S.card) ^ t := by
    intro S
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_mul h0,
      mul_comm]
  simp only [hpow]
  have e1 : ∑ S : Finset ι, ρ ^ S.card * cw π S f = ∑ S : Finset ι, cw π S f * ρ ^ S.card :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ S : Finset ι, (ρ ^ S.card) ^ t * cw π S f =
      ∑ S : Finset ι, cw π S f * (ρ ^ S.card) ^ t :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [e1, e2]
  refine rpow_sum_le_sum_rpow univ (fun S => cw π S f) (fun S => ρ ^ S.card)
    (fun S _ => cw_nonneg π S f) ?_ (fun S _ => pow_nonneg h0 _) ht
  rw [← cl2sq_eq_sum_cw]; exact hf

/- ### Padding and reindexing -/

lemma cexpect_pi_sumInl {κ : Type} [Fintype κ] [DecidableEq κ] (π : FinProb α)
    (g : (ι → α) → ℂ) :
    (π.pi (ι ⊕ κ)).cexpect (fun y => g (y ∘ Sum.inl)) = (π.pi ι).cexpect g := by
  have h1 : (π.pi (ι ⊕ κ)).expect (fun y => (g (y ∘ Sum.inl)).re) =
      (π.pi ι).expect (fun y => (g y).re) := FinProb.expect_sumInl π (fun y => (g y).re)
  have h2 : (π.pi (ι ⊕ κ)).expect (fun y => (g (y ∘ Sum.inl)).im) =
      (π.pi ι).expect (fun y => (g y).im) := FinProb.expect_sumInl π (fun y => (g y).im)
  rw [cexpect_eq_re_add_im, cexpect_eq_re_add_im (π.pi ι) g, h1, h2]

lemma cstab_sumInl {κ : Type} [Fintype κ] [DecidableEq κ] (π : FinProb α) (ρ : ℝ)
    (g : (ι → α) → ℂ) :
    cstab π ρ (fun y : ι ⊕ κ → α => g (y ∘ Sum.inl)) = cstab π ρ g := by
  have h1 : stab π ρ (fun y : ι ⊕ κ → α => (g (y ∘ Sum.inl)).re) =
      stab π ρ (fun y => (g y).re) := stab_sumInl π ρ (fun y => (g y).re)
  have h2 : stab π ρ (fun y : ι ⊕ κ → α => (g (y ∘ Sum.inl)).im) =
      stab π ρ (fun y => (g y).im) := stab_sumInl π ρ (fun y => (g y).im)
  rw [cstab_eq_re_add_im, cstab_eq_re_add_im, h1, h2]

lemma cexpect_pi_equiv {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {β : Type}
    [Fintype β] (π : FinProb β) (g : (ι → β) → ℂ) :
    (π.pi κ).cexpect (fun y => g (y ∘ e.symm)) = (π.pi ι).cexpect g := by
  unfold FinProb.cexpect
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl β)) _ _ fun y => ?_
  have hp : ∏ j : ι, π.prob ((Equiv.arrowCongr e (Equiv.refl β)) y j) = ∏ i, π.prob (y i) := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact Equiv.prod_comp e.symm (fun i => π.prob (y i))
  have : (π.pi κ).prob y = (π.pi ι).prob ((Equiv.arrowCongr e (Equiv.refl β)) y) := by
    rw [FinProb.pi_prob, FinProb.pi_prob, hp]
  rw [this]
  rfl

lemma cnoiseOp_equiv {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (π : FinProb α)
    (ρ : ℝ) (g : (ι → α) → ℂ) (x : κ → α) :
    cnoiseOp π ρ (fun y : κ → α => g (y ∘ e.symm)) x = cnoiseOp π ρ g (x ∘ e.symm) := by
  unfold cnoiseOp
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α)) _ _ fun y => ?_
  have hp : ∏ j : ι, noiseKernel π ρ ((x ∘ e.symm) j) ((Equiv.arrowCongr e (Equiv.refl α)) y j)
      = ∏ i, noiseKernel π ρ (x i) (y i) := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact Equiv.prod_comp e.symm (fun i => noiseKernel π ρ (x i) (y i))
  rw [hp]
  rfl

lemma cstab_equiv {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (π : FinProb α) (ρ : ℝ)
    (g : (ι → α) → ℂ) :
    cstab π ρ (fun y : κ → α => g (y ∘ e.symm)) = cstab π ρ g := by
  unfold cstab
  simp only [cnoiseOp_equiv]
  exact cexpect_pi_equiv e π (fun z => g z * star (cnoiseOp π ρ g z))

/-- padded joint correlation -/
lemma cexpect_pi_joint_sumInl {k : ℕ} {A : Fin k → Type} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (μ : FinProb (∀ i, A i)) (f : ∀ i, (ι → A i) → ℂ) :
    (μ.pi (ι ⊕ κ)).cexpect (fun X => ∏ i, f i (fun t => X (Sum.inl t) i))
      = (μ.pi ι).cexpect (fun X => ∏ i, f i (fun t => X t i)) :=
  cexpect_pi_sumInl (α := ∀ i, A i) (κ := κ) μ (fun X => ∏ i, f i (fun t => X t i))

open scoped ComplexOrder in
theorem padding_removes_large_n {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (μ : FinProb (∀ i, A i)) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → ∀ f : ∀ i, (Fin n → A i) → ℂ, (∀ i x, ‖f i x‖ ≤ 1) →
      ε ≤ ‖(μ.pi (Fin n)).cexpect fun X => ∏ i, f i fun t => X t i‖ →
      ∀ i, (δ : ℂ) ≤ cstab (μ.marginalPi i) (1 - δ) (f i)) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ f : ∀ i, (ι → A i) → ℂ, (∀ i x, ‖f i x‖ ≤ 1) →
      ε ≤ ‖(μ.pi ι).cexpect fun X => ∏ i, f i fun t => X t i‖ →
      ∀ i, (δ : ℂ) ≤ cstab (μ.marginalPi i) (1 - δ) (f i) := by
  intro ι _ _ f hf hcorr i
  have hcard : Fintype.card (ι ⊕ Fin n₀) = Fintype.card ι + n₀ := by simp
  let e : Fin (Fintype.card ι + n₀) ≃ ι ⊕ Fin n₀ := (Fintype.equivFinOfCardEq hcard).symm
  have hc : (μ.pi (Fin (Fintype.card ι + n₀))).cexpect
      (fun X => ∏ i, f i (fun s => (fun t => X t i) (e.symm (Sum.inl s)))) =
      (μ.pi ι).cexpect (fun X => ∏ i, f i (fun t => X t i)) :=
    (cexpect_pi_equiv e μ (fun Y => ∏ i, f i (fun t => Y (Sum.inl t) i))).trans
      (cexpect_pi_joint_sumInl μ f)
  have key := h (Fintype.card ι + n₀) (Nat.le_add_left _ _)
    (fun i z => f i (fun t => z (e.symm (Sum.inl t)))) (fun i z => hf i _)
    (hcorr.trans (le_of_eq (congrArg norm hc.symm))) i
  exact le_of_le_of_eq key
    ((cstab_equiv e (μ.marginalPi i) (1 - δ) (fun y : ι ⊕ Fin n₀ → A i => f i (y ∘ Sum.inl))).trans
      (cstab_sumInl (κ := Fin n₀) (μ.marginalPi i) (1 - δ) (f i)))

end W1

section Tensor

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- tensor power `f^{⊗m}` on `ι × Fin m` -/
def tensorPow (m : ℕ) (f : (ι → α) → ℂ) : (ι × Fin m → α) → ℂ :=
  fun x => ∏ j : Fin m, f (fun i => x (i, j))

lemma norm_tensorPow_le (m : ℕ) (f : (ι → α) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : ι × Fin m → α) :
    ‖tensorPow m f x‖ ≤ 1 := by
  unfold tensorPow
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => hf _

/-- `ι × Fin m → β` as `m` copies of `ι → β`. -/
def tpEquiv {β : Type} (ι : Type) (m : ℕ) : (ι × Fin m → β) ≃ (Fin m → ι → β) :=
  (Equiv.curry ι (Fin m) β).trans (Equiv.piComm fun _ _ => β)

lemma cexpect_pi_prod_fin (m : ℕ) (π : FinProb α) (H : (ι → α) → ℂ) :
    (π.pi (ι × Fin m)).cexpect (fun X => ∏ j : Fin m, H (fun s => X (s, j))) =
      ((π.pi ι).cexpect H) ^ m := by
  unfold FinProb.cexpect
  rw [← (tpEquiv (β := α) ι m).symm.sum_comp]
  have hp : ∀ Z : Fin m → ι → α, (π.pi (ι × Fin m)).prob ((tpEquiv ι m).symm Z) =
      ∏ j, (π.pi ι).prob (Z j) := by
    intro Z
    rw [FinProb.pi_prob, Fintype.prod_prod_type, Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => rfl
  have hH : ∀ Z : Fin m → ι → α, ∏ j : Fin m, H (fun s => (tpEquiv ι m).symm Z (s, j)) =
      ∏ j, H (Z j) := fun Z => rfl
  simp only [hp, hH, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (y : ι → α) => (((π.pi ι).prob y : ℝ) : ℂ) * H y)]
  simp [Finset.prod_const]

lemma cnoiseOp_tensorPow (m : ℕ) (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ)
    (x : ι × Fin m → α) :
    cnoiseOp π ρ (tensorPow m f) x = ∏ j : Fin m, cnoiseOp π ρ f (fun s => x (s, j)) := by
  unfold cnoiseOp
  rw [← (tpEquiv (β := α) ι m).symm.sum_comp]
  have hp : ∀ Z : Fin m → ι → α,
      ∏ p : ι × Fin m, noiseKernel π ρ (x p) (((tpEquiv ι m).symm Z) p) =
        ∏ j, ∏ s, noiseKernel π ρ (x (s, j)) (Z j s) := by
    intro Z
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    rfl
  have hs : ∀ (Z : Fin m → ι → α) (j : Fin m),
      (fun s => (tpEquiv ι m).symm Z (s, j)) = Z j := fun _ _ => rfl
  simp only [hp, tensorPow, hs, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (y : ι → α) =>
    (∏ s, ((noiseKernel π ρ (x (s, j)) (y s) : ℝ) : ℂ)) * f y)]

lemma cexpect_pi_tensorPow {k : ℕ} {A : Fin k → Type} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)]
    (m : ℕ) (μ : FinProb (∀ i, A i)) (f : ∀ i, (ι → A i) → ℂ) :
    (μ.pi (ι × Fin m)).cexpect (fun X => ∏ i, tensorPow m (f i) (fun t => X t i))
      = ((μ.pi ι).cexpect (fun X => ∏ i, f i (fun t => X t i))) ^ m := by
  rw [← cexpect_pi_prod_fin (α := ∀ i, A i) m μ (fun Y => ∏ i, f i (fun t => Y t i))]
  congr 1
  funext X
  simp only [tensorPow]
  exact Finset.prod_comm

lemma cstab_tensorPow (m : ℕ) (π : FinProb α) (ρ : ℝ) (f : (ι → α) → ℂ) :
    cstab π ρ (tensorPow m f) = (cstab π ρ f) ^ m := by
  unfold cstab
  rw [← cexpect_pi_prod_fin m π (fun z => f z * star (cnoiseOp π ρ f z))]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [cnoiseOp_tensorPow, tensorPow, star_prod, Finset.prod_mul_distrib]

end Tensor

end TrackB

end RestrictedPolynomials

end

end


section

/- Source module RestrictedPolynomials.TrackB.Restrict -/
/-
# Track B: random restrictions and the mixture calculus

Sources: paper IV (`writeup_stability.tex`) L1114-1135 (restriction triple); CSP_6 `main.tex`
L231-237, L752-753 (random restriction, mixture calculus part 1); CSP_7 `kcsp.tex` L541-543,
L765-767 (mixture restriction part 1, final restriction identity).

Covers paper IV `definition-restriction`, `definition-mixture-restriction` and
`claim-mixture-restriction-preserves-measure`; CSP_6 `definition-random-restriction` and
`definition-random-restriction#mixture-calculus` (part 1 only); CSP_7
`lemma:kcsp#mixture-random-restriction` (part 1 only) and `thm:kcsp#final-restriction-identity`.

Two source conventions share one Bernoulli model (`subsetExpect`): `restrictFree` (paper IV: the set
`L` is live) and `restrictFix` (CSP_6/CSP_7: the set `F` is fixed); `restrictFree_eq_restrictFix` is the
bridge (`F = Lᶜ`), and `subsetExpect_compl` flips the probability `q ↔ 1 - q`.
-/

section

open Finset
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section Restrict
variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the point `(x_F = z, x_{Fᶜ} = y)` -/
def glueFix (F : Finset ι) (z : F → α) (y : ↥Fᶜ → α) : ι → α :=
  fun i => if h : i ∈ F then z ⟨i, h⟩ else y ⟨i, mem_compl.2 h⟩

/-- `f_{F→z}` fixing the coordinates in `F` (CSP6/CSP7 convention). -/
def restrictFix (F : Finset ι) (z : F → α) (f : (ι → α) → ℂ) : (↥Fᶜ → α) → ℂ :=
  fun y => f (glueFix F z y)

/-- the point `(x_L = y, x_{Lᶜ} = z)` -/
def glueFree (L : Finset ι) (y : L → α) (z : ↥Lᶜ → α) : ι → α :=
  fun i => if h : i ∈ L then y ⟨i, h⟩ else z ⟨i, mem_compl.2 h⟩

/-- `f_{Lᶜ→z}` as a function of the live coordinates `L` (paper IV convention). -/
def restrictFree (L : Finset ι) (z : ↥Lᶜ → α) (f : (ι → α) → ℂ) : (L → α) → ℂ :=
  fun y => f (glueFree L y z)

/-- `𝔼_{I ∼_q [n]} G(I)`: `I` contains each coordinate independently with probability `q`. -/
def subsetExpect (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset ι → ℂ) : ℂ :=
  ((bernoulli q h0 h1).pi ι).cexpect fun s => G (trueSet s)

/-- `𝔼_{I ⊆_ρ [n], z ∼ D₂^{Ī}} Φ(I, f_{Ī→z})`. -/
def mixtureRestrictionExpect (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (D₂ : FinProb α)
    (f : (ι → α) → ℂ) (Φ : ∀ I : Finset ι, ((↥I → α) → ℂ) → ℂ) : ℂ :=
  subsetExpect ρ h0 h1 fun I => (D₂.pi ↥Iᶜ).cexpect fun z => Φ I (restrictFree I z f)

theorem restrictFree_eq_restrictFix (L : Finset ι) (z : ↥Lᶜ → α) (f : (ι → α) → ℂ)
    (y : L → α) :
    restrictFree L z f y = restrictFix Lᶜ z f (fun i => y ⟨i.1, by simpa using i.2⟩) := by
  unfold restrictFree restrictFix
  congr 1
  funext i
  by_cases h : i ∈ L
  · have h' : i ∉ Lᶜ := by simpa using h
    simp [glueFree, glueFix, h, h']
  · have h' : i ∈ Lᶜ := by simpa using h
    simp [glueFree, glueFix, h, h']

/- ### Helpers -/

/-- Flipping the sampled set: `𝔼_{I ∼_q} G(I) = 𝔼_{I ∼_{1-q}} G(Iᶜ)`. -/
theorem subsetExpect_compl (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset ι → ℂ) :
    subsetExpect q h0 h1 G =
      subsetExpect (1 - q) (by linarith) (by linarith) (fun I => G Iᶜ) := by
  unfold subsetExpect FinProb.cexpect
  let e : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun _ => (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hs : trueSet (e s) = (trueSet s)ᶜ := by
    ext i; simp [e, trueSet]
  show _ = (((bernoulli (1 - q) _ _).pi ι).prob (e s) : ℂ) * G (trueSet (e s))ᶜ
  have hp : ((bernoulli q h0 h1).pi ι).prob s = ((bernoulli (1 - q) (by linarith)
      (by linarith)).pi ι).prob (e s) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [e, Equiv.piCongrRight_apply]
    cases h : s i <;> simp [bernoulli, h]
  rw [hs, compl_compl, hp]

/-- evaluating the weighted sum over a glued pair -/
theorem inner_glue (A B : FinProb α) (I : Finset ι) (G : (ι → α) → ℂ) :
    (B.pi ↥Iᶜ).cexpect (fun z => (A.pi ↥I).cexpect fun y => G (glueFree I y z)) =
      ∑ x, ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x := by
  let e : (↥I → α) × (↥Iᶜ → α) ≃ (ι → α) :=
    { toFun := fun p => glueFree I p.1 p.2
      invFun := fun x => (fun i => x i, fun i => x i)
      left_inv := by
        rintro ⟨y, z⟩
        refine Prod.ext ?_ ?_
        · funext i; simp [glueFree, i.2]
        · funext i
          have : (i : ι) ∉ I := mem_compl.1 i.2
          simp [glueFree, this]
      right_inv := by
        intro x; funext i; by_cases h : i ∈ I <;> simp [glueFree, h] }
  have hw : ∀ p : (↥I → α) × (↥Iᶜ → α),
      (∏ i, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) : ℝ) =
        (A.pi ↥I).prob p.1 * (B.pi ↥Iᶜ).prob p.2 := by
    intro p
    rw [← prod_mul_prod_compl I]
    have h1 : ∏ i ∈ I, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) =
        (A.pi ↥I).prob p.1 := by
      rw [prod_congr rfl (g := fun i => A.prob (e p i)) (fun i hi => by simp [hi]),
        ← prod_coe_sort I]
      exact prod_congr rfl fun i _ => by simp [e, glueFree, i.2]
    have h2 : ∏ i ∈ Iᶜ, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) =
        (B.pi ↥Iᶜ).prob p.2 := by
      rw [prod_congr rfl (g := fun i => B.prob (e p i)) (fun i hi => by simp at hi; simp [hi]),
        ← prod_coe_sort Iᶜ]
      refine prod_congr rfl fun i _ => ?_
      have : (i : ι) ∉ I := mem_compl.1 i.2
      simp [e, glueFree, this]
    rw [h1, h2]
  symm
  rw [← Fintype.sum_equiv e (fun p => ((∏ i, (if i ∈ I then A.prob (e p i)
      else B.prob (e p i)) : ℝ) : ℂ) * G (e p)) _ (fun p => rfl)]
  simp only [hw, FinProb.cexpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  push_cast
  ring

/-- the Bernoulli average of the glued weights -/
theorem subsetExpect_weights {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : FinProb α)
    (W : Finset ι → (ι → α) → ℂ)
    (hW : ∀ I x, W I x = ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ)) 
    (G : (ι → α) → ℂ) :
    subsetExpect q h0 h1 (fun I => ∑ x, W I x * G x) =
      ∑ x, ((∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) : ℝ) : ℂ) * G x := by
  have hr : ∀ x : ι → α, ∑ s : ι → Bool, ((bernoulli q h0 h1).pi ι).prob s *
      (∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i))) =
      ∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) := by
    intro x
    have : ∀ s : ι → Bool, ((bernoulli q h0 h1).pi ι).prob s *
        (∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i))) =
        ∏ i, ((bernoulli q h0 h1).prob (s i) *
          (if s i = true then A.prob (x i) else B.prob (x i))) := by
      intro s
      rw [prod_mul_distrib]
      simp [FinProb.pi, trueSet]
    simp only [this]
    rw [← Fintype.prod_sum (fun i b => (bernoulli q h0 h1).prob b *
          (if b = true then A.prob (x i) else B.prob (x i)))]
    refine prod_congr rfl fun i _ => ?_
    simp [bernoulli]
  unfold subsetExpect FinProb.cexpect
  simp only [hW, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h2 : ∑ s : ι → Bool, (((bernoulli q h0 h1).pi ι).prob s : ℂ) *
      (((∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x) =
      ((∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) : ℝ) : ℂ) * G x := by
    rw [← hr x]
    push_cast
    rw [Finset.sum_mul]
    exact sum_congr rfl fun s _ => by ring
  exact h2

/-- Exchanging two complex expectations. -/
theorem cexpect_comm {β γ : Type} [Fintype β] [Fintype γ] (P : FinProb β) (Q : FinProb γ)
    (g : β → γ → ℂ) :
    P.cexpect (fun a => Q.cexpect fun b => g a b) = Q.cexpect fun b => P.cexpect fun a => g a b := by
  simp only [FinProb.cexpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- The glued Bernoulli average: the point has law `q A + (1-q) B` coordinatewise. -/
theorem restrict_key {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B μ : FinProb α)
    (hmix : ∀ a, μ.prob a = q * A.prob a + (1 - q) * B.prob a) (G : (ι → α) → ℂ) :
    subsetExpect q h0 h1 (fun I => (B.pi ↥Iᶜ).cexpect fun z =>
      (A.pi ↥I).cexpect fun y => G (glueFree I y z)) = (μ.pi ι).cexpect G := by
  have h : (fun I : Finset ι => (B.pi ↥Iᶜ).cexpect fun z =>
      (A.pi ↥I).cexpect fun y => G (glueFree I y z)) =
      fun I => ∑ x, ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x :=
    funext fun I => inner_glue A B I G
  rw [h, subsetExpect_weights h0 h1 A B (fun I x =>
    ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ)) (fun _ _ => rfl) G]
  unfold FinProb.cexpect
  refine sum_congr rfl fun x _ => ?_
  congr 2
  exact prod_congr rfl fun i _ => (hmix (x i)).symm

theorem mixture_restriction_law {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (μ D₁ D₂ : FinProb α)
    (hmix : ∀ a, μ.prob a = ρ * D₁.prob a + (1 - ρ) * D₂.prob a) (x : ι → α) :
    subsetExpect ρ hρ0.le hρ1.le (fun I => (D₂.pi ↥Iᶜ).cexpect fun z =>
      (D₁.pi ↥I).cexpect fun y => if glueFree I y z = x then (1 : ℂ) else 0) =
      (((μ.pi ι).prob x : ℝ) : ℂ) := by
  rw [restrict_key hρ0.le hρ1.le D₁ D₂ μ hmix (fun x' => if x' = x then (1 : ℂ) else 0)]
  simp [FinProb.cexpect]

theorem mixture_restriction_expect {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (μ D₁ D₂ : FinProb α)
    (hmix : ∀ a, μ.prob a = ρ * D₁.prob a + (1 - ρ) * D₂.prob a) (f : (ι → α) → ℂ) :
    mixtureRestrictionExpect ρ hρ0.le hρ1.le D₂ f (fun I g => (D₁.pi ↥I).cexpect g) =
      (μ.pi ι).cexpect f :=
  restrict_key hρ0.le hρ1.le D₁ D₂ μ hmix f

theorem mixture_restriction_sqNorm {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (μ D₁ D₂ : FinProb α)
    (hmix : ∀ a, μ.prob a = ρ * D₁.prob a + (1 - ρ) * D₂.prob a) (f : (ι → α) → ℂ) :
    mixtureRestrictionExpect ρ hρ0.le hρ1.le D₂ f (fun I g => ((cl2sq D₁ g : ℝ) : ℂ)) =
      ((cl2sq μ f : ℝ) : ℂ) := by
  have hc : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (ν : FinProb α) (g : (κ → α) → ℂ),
      ((cl2sq ν g : ℝ) : ℂ) = (ν.pi κ).cexpect fun y => ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
    intro κ _ _ ν g
    simp [cl2sq, FinProb.expect, FinProb.cexpect]
  rw [hc μ f]
  have := restrict_key hρ0.le hρ1.le D₁ D₂ μ hmix (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ))
  rw [← this]
  unfold mixtureRestrictionExpect
  simp only [hc D₁]
  rfl

theorem mixture_calculus {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (π ν π' : FinProb α)
    (hmix : ∀ a, π.prob a = (1 - ρ) * ν.prob a + ρ * π'.prob a) (F : (ι → α) → ℂ) :
    (π.pi ι).cexpect F =
      subsetExpect (1 - ρ) (by linarith) (by linarith) fun I =>
        (ν.pi ↥I).cexpect fun w => (π'.pi ↥Iᶜ).cexpect (restrictFix I w F) := by
  have := restrict_key (q := 1 - ρ) (by linarith) (by linarith) ν π' π
    (fun a => by rw [hmix a]; ring) F
  rw [← this]
  congr 1
  funext I
  exact cexpect_comm _ _ _

/- ### The joint law of one coordinate pair under the noise kernel -/

/-- the law of `(x, y)` with `x ∼ π` and `y ∼_ρ x`, on the alphabet `α × α` -/
def jointNoise (π : FinProb α) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : FinProb (α × α) where
  prob p := π.prob p.1 * noiseKernel π ρ p.1 p.2
  nonneg p := mul_nonneg (π.nonneg _) (by
    unfold noiseKernel
    exact add_nonneg (mul_nonneg h0 (by split_ifs <;> norm_num))
      (mul_nonneg (by linarith) (π.nonneg _)))
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have : ∀ a, ∑ b, π.prob a * noiseKernel π ρ a b = π.prob a := by
      intro a
      simp only [noiseKernel, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        π.sum_eq_one]
      simp
    simp only [this, π.sum_eq_one]

omit [DecidableEq ι] in
/-- complex stability as an expectation over pairs -/
theorem cstab_eq_joint (π : FinProb α) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {κ : Type} [Fintype κ] [DecidableEq κ] (g : (κ → α) → ℂ) :
    cstab π ρ g = ((jointNoise π ρ h0 h1).pi κ).cexpect
      fun p => g (fun i => (p i).1) * star (g (fun i => (p i).2)) := by
  let e : (κ → α × α) ≃ (κ → α) × (κ → α) :=
    Equiv.arrowProdEquivProdArrow κ (fun _ => α) (fun _ => α)
  unfold cstab cnoiseOp FinProb.cexpect
  rw [← Fintype.sum_equiv e.symm (fun q : (κ → α) × (κ → α) => (((jointNoise π ρ h0 h1).pi κ).prob
      (e.symm q) : ℂ) * (g q.1 * star (g q.2))) _ (fun p => by simp [e]),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [star_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have : ((jointNoise π ρ h0 h1).pi κ).prob (e.symm (x, y)) =
      ((π.pi κ).prob x) * ∏ i, noiseKernel π ρ (x i) (y i) := by
    simp only [FinProb.pi, jointNoise, e, prod_mul_distrib]
    rfl
  rw [this, star_mul', show star (((∏ i, noiseKernel π ρ (x i) (y i) : ℝ)) : ℂ) =
    ((∏ i, noiseKernel π ρ (x i) (y i) : ℝ) : ℂ) from Complex.conj_ofReal _]
  push_cast
  ring

omit [DecidableEq ι] in
/-- at `ρ = 1` the pair is supported on the diagonal -/
theorem joint_one_diag (π : FinProb α) {κ : Type} [Fintype κ] [DecidableEq κ]
    (H : (κ → α × α) → ℂ) :
    ((jointNoise π 1 zero_le_one le_rfl).pi κ).cexpect H =
      (π.pi κ).cexpect fun z => H (fun j => (z j, z j)) := by
  let e : (κ → α × α) ≃ (κ → α) × (κ → α) :=
    Equiv.arrowProdEquivProdArrow κ (fun _ => α) (fun _ => α)
  unfold FinProb.cexpect
  rw [← Fintype.sum_equiv e.symm (fun q : (κ → α) × (κ → α) => (((jointNoise π 1 zero_le_one
      le_rfl).pi κ).prob (e.symm q) : ℂ) * H (e.symm q)) _ (fun p => by simp [e]),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  have hJ : ∀ z2 : κ → α, ((jointNoise π 1 zero_le_one le_rfl).pi κ).prob (e.symm (z, z2)) =
      (π.pi κ).prob z * (if z = z2 then 1 else 0) := by
    intro z2
    have : ∀ j, (jointNoise π 1 zero_le_one le_rfl).prob (z j, z2 j) =
        π.prob (z j) * (if z j = z2 j then 1 else 0) := by
      intro j; simp [jointNoise, noiseKernel]
    simp only [FinProb.pi, e]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, this, prod_mul_distrib,
      Finset.prod_boole, mem_univ, forall_true_left, funext_iff]
  simp only [hJ]
  rw [Finset.sum_eq_single z]
  · simp only [ite_true, mul_one]; rfl
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem stab_eq_expect_restriction (π : FinProb α) {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : (ι → α) → ℂ) :
    cstab π (1 - γ * δ) f =
      subsetExpect (1 - δ) (by linarith) (by linarith) fun I =>
        (π.pi ↥I).cexpect fun z => cstab π (1 - γ) (restrictFix I z f) := by
  have hgd0 : 0 ≤ γ * δ := mul_nonneg hγ0 hδ0
  have hgd1 : γ * δ ≤ 1 := by nlinarith
  have hJ0 : 0 ≤ 1 - γ * δ := by linarith
  have hJ1 : 1 - γ * δ ≤ 1 := by linarith
  have hK0 : 0 ≤ 1 - γ := by linarith
  have hK1 : 1 - γ ≤ 1 := by linarith
  have hmix : ∀ a : α × α, (jointNoise π (1 - γ * δ) hJ0 hJ1).prob a =
      (1 - δ) * (jointNoise π 1 zero_le_one le_rfl).prob a +
        δ * (jointNoise π (1 - γ) hK0 hK1).prob a := by
    intro a
    simp only [jointNoise, noiseKernel]
    ring
  rw [cstab_eq_joint π (1 - γ * δ) hJ0 hJ1 f,
    mixture_calculus hδ0 hδ1 (jointNoise π (1 - γ * δ) hJ0 hJ1) (jointNoise π 1 zero_le_one le_rfl)
      (jointNoise π (1 - γ) hK0 hK1) hmix]
  congr 1
  funext I
  rw [joint_one_diag]
  congr 1
  funext z
  rw [cstab_eq_joint π (1 - γ) hK0 hK1]
  congr 1
  funext p
  simp only [restrictFix]
  have h1 : (fun i => (glueFix I (fun j => (z j, z j)) p i).1) = glueFix I z (fun i => (p i).1) := by
    funext i; by_cases h : i ∈ I <;> simp [glueFix, h]
  have h2 : (fun i => (glueFix I (fun j => (z j, z j)) p i).2) = glueFix I z (fun i => (p i).2) := by
    funext i; by_cases h : i ∈ I <;> simp [glueFix, h]
  rw [h1, h2]

end Restrict
end TrackB
end RestrictedPolynomials
end

end


section

/- Source module RestrictedPolynomials.TrackB.SwapNorm -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Track B, file 3: the box inner product and the swap norm

Source: CSP_6 (arXiv:2411.15133v1 `main.tex`), l. 329-342 (`def:swap`, `def:swapnorm`),
l. 519-527 (`def:box`), l. 532-541 (`lemma:boxstuff`), l. 586-590 (`lemma:box`),
l. 598-601 (`lemma:l2`), l. 620-637 (`lemma:cs1`, `eq:iden`), l. 648-651 (`cor:norm`).
Covers CSP_6 `def:swapnorm` (with `def:swap`, `def:box`), `lemma:boxstuff`,
`lemma:box`, `lemma:l2`, `lemma:cs1`, `eq:iden` and `cor:norm`.

**Source correction.** The first assertion of `lemma:boxstuff` is false as printed:
the Cauchy-Schwarz grouping by the `S`-coordinates yields
`‖box S f₁ f₂ f₃ f₄‖² ≤ box S f₁ f₃ f₃ f₁ * box S f₂ f₄ f₄ f₂` (not `box S f₁ f₃ f₁ f₃ * ...`).
This is `box_sq_le`. The source's second coupling (grouping by `S̄`) is true as printed and is
`box_sq_le'`.

The uniform measure on `ι → α` is `Finset.expect` over `Finset.univ`.
-/

section

open Finset
open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapNorm

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- squared `L²` norm w.r.t. the uniform measure -/
def l2sq (f : (ι → α) → ℂ) : ℝ := 𝔼 x : ι → α, ‖f x‖ ^ 2

/-- Box inner product (CSP6 Def `box`, l.519-527). -/
def box (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α,
    f₁ x * f₂ y * star (f₃ (S.piecewise y x)) * star (f₄ (S.piecewise x y))

/-- The swap `(x', y')` of `(x, y)` by a coordinatewise coin vector `b` (CSP6 Def `swap`, l.329-332). -/
def swapL (b : ι → Bool) (x y : ι → α) : (ι → α) := fun i => if b i then y i else x i
def swapR (b : ι → Bool) (x y : ι → α) : (ι → α) := fun i => if b i then x i else y i

/-- Swap inner product (CSP6 Def `swapnorm`, l.335-342). -/
def val (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α, 𝔼 b : ι → Bool,
    f₁ x * f₂ y * star (f₃ (swapL b x y)) * star (f₄ (swapR b x y))

/- ### Elementary lemmas on the swap -/

lemma swapL_swapL (b : ι → Bool) (x y : ι → α) :
    swapL b (swapL b x y) (swapR b x y) = x := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]

lemma swapR_swapL (b : ι → Bool) (x y : ι → α) :
    swapR b (swapL b x y) (swapR b x y) = y := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]

/-- the swap by `b` as an involutive bijection of pairs -/
def swapE (b : ι → Bool) : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) where
  toFun p := (swapL b p.1 p.2, swapR b p.1 p.2)
  invFun p := (swapL b p.1 p.2, swapR b p.1 p.2)
  left_inv p := by simp [swapL_swapL, swapR_swapL]
  right_inv p := by simp [swapL_swapL, swapR_swapL]

section expect_lemmas
variable {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

lemma expect_expect_swap (b : ι → Bool) (g : (ι → α) → (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 y : ι → α, g (swapL b x y) (swapR b x y) = 𝔼 x : ι → α, 𝔼 y : ι → α, g x y := by
  rw [← Finset.expect_product' (f := fun x y => g (swapL b x y) (swapR b x y)),
    ← Finset.expect_product' (f := g)]
  exact Fintype.expect_equiv (swapE b) _ _ (fun p => rfl)

lemma expect_expect_const (h : (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 _y : ι → α, h x = 𝔼 x : ι → α, h x := by
  rcases isEmpty_or_nonempty (ι → α) with hn | hn
  · simp
  · simp

lemma expect_swapL (b : ι → Bool) (h : (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 y : ι → α, h (swapL b x y) = 𝔼 x : ι → α, h x := by
  rw [expect_expect_swap b (fun x _ => h x), expect_expect_const]

lemma expect_swapR (b : ι → Bool) (h : (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 y : ι → α, h (swapR b x y) = 𝔼 x : ι → α, h x := by
  rw [expect_expect_swap b (fun _ y => h y), Finset.expect_comm, expect_expect_const]

end expect_lemmas

/-- the coin vector of a set `S` -/
def ind (S : Finset ι) : ι → Bool := fun i => decide (i ∈ S)

lemma swapL_ind (S : Finset ι) (x y : ι → α) : swapL (ind S) x y = S.piecewise y x := by
  funext i; by_cases h : i ∈ S <;> simp [swapL, ind, h]

lemma swapR_ind (S : Finset ι) (x y : ι → α) : swapR (ind S) x y = S.piecewise x y := by
  funext i; by_cases h : i ∈ S <;> simp [swapR, ind, h]

lemma piecewise_piecewise_piecewise (S : Finset ι) (a b c d : ι → α) :
    S.piecewise (S.piecewise a b) (S.piecewise c d) = S.piecewise a d := by
  funext i; by_cases h : i ∈ S <;> simp [h]

/-- `box` as an expectation over the swap by `ind S`. -/
lemma box_eq_swap (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (f₃ (swapL (ind S) x y)) * star (f₄ (swapR (ind S) x y)) := by
  simp only [box, swapL_ind, swapR_ind]

section expect_lemmas
variable {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

/-- averaging out the `S̄`-coordinates: `x = S.piecewise p z` -/
lemma expect_expect_piecewise (S : Finset ι) (h : (ι → α) → M) :
    𝔼 p : ι → α, 𝔼 z : ι → α, h (S.piecewise p z) = 𝔼 x : ι → α, h x := by
  rw [Finset.expect_comm]
  have := expect_swapL (ind S) h
  simpa only [swapL_ind] using this

lemma expect_four_piecewise (S : Finset ι) (Φ : (ι → α) → (ι → α) → M) :
    𝔼 p : ι → α, 𝔼 q : ι → α, 𝔼 z : ι → α, 𝔼 w : ι → α,
      Φ (S.piecewise p z) (S.piecewise q w) = 𝔼 x : ι → α, 𝔼 y : ι → α, Φ x y := by
  have h1 : ∀ p z : ι → α, 𝔼 q : ι → α, 𝔼 w : ι → α, Φ (S.piecewise p z) (S.piecewise q w) =
      𝔼 y : ι → α, Φ (S.piecewise p z) y := fun p z =>
    expect_expect_piecewise S (fun y => Φ (S.piecewise p z) y)
  have h2 : ∀ p : ι → α, 𝔼 q : ι → α, 𝔼 z : ι → α, 𝔼 w : ι → α,
      Φ (S.piecewise p z) (S.piecewise q w) =
      𝔼 z : ι → α, 𝔼 y : ι → α, Φ (S.piecewise p z) y := fun p => by
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl (fun z _ => h1 p z)
  simp_rw [h2]
  exact expect_expect_piecewise S (fun x => 𝔼 y : ι → α, Φ x y)

end expect_lemmas

lemma star_expect {κ : Type*} (s : Finset κ) (f : κ → ℂ) :
    star (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, star (f i) :=
  map_expect (starRingEnd ℂ) f s

/-- Cauchy-Schwarz for the uniform expectation of a product of complex functions. -/
lemma norm_expect_mul_sq_le {κ : Type*} (s : Finset κ) (u w : κ → ℂ) :
    ‖𝔼 i ∈ s, u i * w i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i‖ ^ 2) * 𝔼 i ∈ s, ‖w i‖ ^ 2 := by
  calc ‖𝔼 i ∈ s, u i * w i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i * w i‖) ^ 2 := by
        gcongr; exact RCLike.norm_expect_le (K := ℂ)
    _ = (𝔼 i ∈ s, ‖u i‖ * ‖w i‖) ^ 2 := by simp only [norm_mul]
    _ ≤ _ := Finset.expect_mul_sq_le_sq_mul_sq s _ _

/-- The auxiliary function of the Cauchy-Schwarz proof of `box_sq_le`. -/
def boxA (S : Finset ι) (f g : (ι → α) → ℂ) (p q : ι → α) : ℂ :=
  𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z))

lemma box_eq_expect_boxA (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = 𝔼 p : ι → α, 𝔼 q : ι → α,
      boxA S f₁ f₃ p q * boxA S f₂ f₄ q p := by
  have key : ∀ p q : ι → α, boxA S f₁ f₃ p q * boxA S f₂ f₄ q p =
      𝔼 z : ι → α, 𝔼 w : ι → α, (fun x y : ι → α =>
        f₁ x * f₂ y * star (f₃ (S.piecewise y x)) * star (f₄ (S.piecewise x y)))
          (S.piecewise p z) (S.piecewise q w) := by
    intro p q
    simp only [boxA, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl (fun z _ => Finset.expect_congr rfl (fun w _ => ?_))
    simp only [piecewise_piecewise_piecewise]
    ring
  simp_rw [key]
  rw [expect_four_piecewise S (fun x y => f₁ x * f₂ y * star (f₃ (S.piecewise y x)) *
    star (f₄ (S.piecewise x y)))]
  rfl

lemma box_swap_eq_expect_norm_sq (S : Finset ι) (f g : (ι → α) → ℂ) :
    box S f g g f = ((𝔼 p : ι → α, 𝔼 q : ι → α, ‖boxA S f g p q‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∀ p q : ι → α, ((‖boxA S f g p q‖ ^ 2 : ℝ) : ℂ) =
      𝔼 z : ι → α, 𝔼 w : ι → α, (fun x y : ι → α =>
        f x * g y * star (g (S.piecewise y x)) * star (f (S.piecewise x y)))
          (S.piecewise p z) (S.piecewise q w) := by
    intro p q
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have : (starRingEnd ℂ) (boxA S f g p q) = 𝔼 w : ι → α,
        star (f (S.piecewise p w)) * g (S.piecewise q w) := by
      simp only [boxA]
      rw [show (starRingEnd ℂ) (𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z)))
        = star (𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z))) from rfl,
        star_expect]
      simp [star_mul']
    rw [this]
    simp only [boxA, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl (fun z _ => Finset.expect_congr rfl (fun w _ => ?_))
    simp only [piecewise_piecewise_piecewise]
    ring
  rw [Complex.ofReal_expect]
  simp_rw [Complex.ofReal_expect, key]
  rw [expect_four_piecewise S (fun x y => f x * g y * star (g (S.piecewise y x)) *
    star (f (S.piecewise x y)))]
  rfl

lemma norm_expect_expect_mul_sq_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (u w : κ₁ → κ₂ → ℂ) :
    ‖𝔼 p : κ₁, 𝔼 q : κ₂, u p q * w p q‖ ^ 2 ≤
      (𝔼 p : κ₁, 𝔼 q : κ₂, ‖u p q‖ ^ 2) * 𝔼 p : κ₁, 𝔼 q : κ₂, ‖w p q‖ ^ 2 := by
  have h := norm_expect_mul_sq_le (Finset.univ ×ˢ (Finset.univ : Finset κ₂))
    (fun r => u r.1 r.2) (fun r => w r.1 r.2)
  rw [← Finset.expect_product' (f := fun p q => u p q * w p q),
    ← Finset.expect_product' (f := fun p q => ‖u p q‖ ^ 2),
    ← Finset.expect_product' (f := fun p q => ‖w p q‖ ^ 2)]
  exact h

/-- `lemma:boxstuff`, assertion 1, CORRECTED pairing (source error, see the module
docstring). -/
lemma box_sq_le (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 2 ≤ (box S f₁ f₃ f₃ f₁).re * (box S f₂ f₄ f₄ f₂).re := by
  rw [box_swap_eq_expect_norm_sq, box_swap_eq_expect_norm_sq, Complex.ofReal_re,
    Complex.ofReal_re, box_eq_expect_boxA]
  refine (norm_expect_expect_mul_sq_le _ _).trans_eq ?_
  congr 1
  exact Finset.expect_comm _ _ _

lemma box_compl (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = box Sᶜ f₁ f₂ f₄ f₃ := by
  simp only [box, Finset.piecewise_compl]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  ring

/-- the source's second coupling (grouping by `S̄`); true as printed. -/
lemma box_sq_le' (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 2 ≤ (box S f₁ f₄ f₁ f₄).re * (box S f₂ f₃ f₂ f₃).re := by
  have h := box_sq_le Sᶜ f₁ f₂ f₄ f₃
  rw [← box_compl] at h
  rw [box_compl S f₁ f₄ f₁ f₄, box_compl S f₂ f₃ f₂ f₃]
  simpa using h

lemma box_pair_sq_le (S : Finset ι) (f g : (ι → α) → ℂ) :
    (box S f g f g).re ^ 2 ≤ (box S f f f f).re * (box S g g g g).re := by
  refine le_trans ?_ (box_sq_le S f g f g)
  have h1 := Complex.abs_re_le_norm (box S f g f g)
  nlinarith [abs_nonneg (box S f g f g).re, sq_abs (box S f g f g).re]

lemma l2sq_nonneg (f : (ι → α) → ℂ) : 0 ≤ l2sq f :=
  Finset.expect_nonneg (fun _ _ => sq_nonneg _)

lemma box_eq_ofReal_pair (S : Finset ι) (f g : (ι → α) → ℂ) :
    box S f g f g = ((𝔼 p : ι → α, 𝔼 q : ι → α, ‖boxA Sᶜ f g p q‖ ^ 2 : ℝ) : ℂ) := by
  rw [box_compl S f g f g]
  exact box_swap_eq_expect_norm_sq _ f g

lemma box_re_nonneg_pair (S : Finset ι) (f g : (ι → α) → ℂ) : 0 ≤ (box S f g f g).re := by
  rw [box_eq_ofReal_pair, Complex.ofReal_re]
  exact Finset.expect_nonneg (fun p _ => Finset.expect_nonneg (fun q _ => sq_nonneg _))

open scoped ComplexOrder in
lemma box_nonneg_pair (S : Finset ι) (f g : (ι → α) → ℂ) : 0 ≤ box S f g f g := by
  rw [box_eq_ofReal_pair, Complex.zero_le_real]
  exact Finset.expect_nonneg (fun p _ => Finset.expect_nonneg (fun q _ => sq_nonneg _))

lemma box_pow4_le (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 4 ≤
      (box S f₁ f₁ f₁ f₁).re * (box S f₂ f₂ f₂ f₂).re * (box S f₃ f₃ f₃ f₃).re *
        (box S f₄ f₄ f₄ f₄).re := by
  have h := box_sq_le' S f₁ f₂ f₃ f₄
  have hx := box_pair_sq_le S f₁ f₄
  have hy := box_pair_sq_le S f₂ f₃
  have n1 := box_re_nonneg_pair S f₁ f₁
  have n2 := box_re_nonneg_pair S f₂ f₂
  have n3 := box_re_nonneg_pair S f₃ f₃
  have n4 := box_re_nonneg_pair S f₄ f₄
  calc ‖box S f₁ f₂ f₃ f₄‖ ^ 4 = (‖box S f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ ((box S f₁ f₄ f₁ f₄).re * (box S f₂ f₃ f₂ f₃).re) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (box S f₁ f₄ f₁ f₄).re ^ 2 * (box S f₂ f₃ f₂ f₃).re ^ 2 := by ring
    _ ≤ ((box S f₁ f₁ f₁ f₁).re * (box S f₄ f₄ f₄ f₄).re) *
          ((box S f₂ f₂ f₂ f₂).re * (box S f₃ f₃ f₃ f₃).re) :=
        mul_le_mul hx hy (sq_nonneg _) (mul_nonneg n1 n4)
    _ = _ := by ring

lemma box_self_le_l2sq_sq (S : Finset ι) (f : (ι → α) → ℂ) : (box S f f f f).re ≤ l2sq f ^ 2 := by
  have hL : 0 ≤ l2sq f ^ 2 := sq_nonneg _
  have key : ‖box S f f f f‖ ^ 2 ≤ (l2sq f ^ 2) ^ 2 := by
    rw [box_eq_swap]
    have h := norm_expect_expect_mul_sq_le (fun x y : ι → α => f x * f y)
      (fun x y : ι → α => star (f (swapL (ind S) x y)) * star (f (swapR (ind S) x y)))
    have e1 : 𝔼 x : ι → α, 𝔼 y : ι → α, ‖f x * f y‖ ^ 2 = l2sq f ^ 2 := by
      simp only [l2sq, norm_mul, mul_pow]
      rw [← Finset.expect_mul_expect, sq]
    have e2 : 𝔼 x : ι → α, 𝔼 y : ι → α,
        ‖star (f (swapL (ind S) x y)) * star (f (swapR (ind S) x y))‖ ^ 2 = l2sq f ^ 2 := by
      simp only [norm_mul, mul_pow, norm_star]
      rw [expect_expect_swap (ind S) (fun x y => ‖f x‖ ^ 2 * ‖f y‖ ^ 2)]
      simp only [l2sq]
      rw [← Finset.expect_mul_expect, sq]
    rw [e1, e2] at h
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · simp only [mul_assoc]
    · ring
  exact (Complex.re_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _) hL).1 key)

/-- sets of coordinates versus coin vectors -/
def coinEquiv : Finset ι ≃ (ι → Bool) where
  toFun := ind
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv S := by ext i; simp [ind]
  right_inv b := by funext i; simp [ind]

/-- Lemma `box` (l.586-590). -/
lemma val_eq_expect_box (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = 𝔼 S : Finset ι, box S f₁ f₂ f₃ f₄ := by
  have h1 : (𝔼 b : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (f₃ (swapL b x y)) * star (f₄ (swapR b x y))) = val f₁ f₂ f₃ f₄ := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_comm _ _ _)
  rw [← h1]
  symm
  refine Fintype.expect_equiv coinEquiv _ _ (fun S => ?_)
  rw [box_eq_swap]
  rfl

lemma val_eq_ofReal_pair (f g : (ι → α) → ℂ) :
    val f g f g = ((𝔼 S : Finset ι, (box S f g f g).re : ℝ) : ℂ) := by
  rw [val_eq_expect_box, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun S _ => ?_)
  rw [box_eq_ofReal_pair, Complex.ofReal_re]

lemma val_re_nonneg_pair (f g : (ι → α) → ℂ) : 0 ≤ (val f g f g).re := by
  rw [val_eq_ofReal_pair, Complex.ofReal_re]
  exact Finset.expect_nonneg (fun S _ => box_re_nonneg_pair S f g)

open scoped ComplexOrder in
lemma val_nonneg_pair (f g : (ι → α) → ℂ) : 0 ≤ val f g f g := by
  rw [val_eq_ofReal_pair, Complex.zero_le_real]
  exact Finset.expect_nonneg (fun S _ => box_re_nonneg_pair S f g)

lemma val_pair_re_eq (f g : (ι → α) → ℂ) :
    (val f g f g).re = 𝔼 S : Finset ι, (box S f g f g).re := by
  rw [val_eq_ofReal_pair, Complex.ofReal_re]

/-- Lemma `l2` (l.598-601), with the implicit absolute value. -/
lemma norm_val_le (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ≤
      Real.sqrt (l2sq f₁) * Real.sqrt (l2sq f₂) * Real.sqrt (l2sq f₃) * Real.sqrt (l2sq f₄) := by
  set C := Real.sqrt (l2sq f₁) * Real.sqrt (l2sq f₂) * Real.sqrt (l2sq f₃) *
    Real.sqrt (l2sq f₄) with hC
  have hC0 : 0 ≤ C := by positivity
  have hC4 : C ^ 4 = l2sq f₁ ^ 2 * l2sq f₂ ^ 2 * l2sq f₃ ^ 2 * l2sq f₄ ^ 2 := by
    have : ∀ g : (ι → α) → ℂ, Real.sqrt (l2sq g) ^ 4 = l2sq g ^ 2 := fun g => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (l2sq_nonneg g)]
    rw [hC]
    simp only [mul_pow, this]
  have hS : ∀ S : Finset ι, ‖box S f₁ f₂ f₃ f₄‖ ≤ C := by
    intro S
    have h := box_pow4_le S f₁ f₂ f₃ f₄
    have n1 := box_re_nonneg_pair S f₁ f₁
    have n2 := box_re_nonneg_pair S f₂ f₂
    have n3 := box_re_nonneg_pair S f₃ f₃
    have n4 := box_re_nonneg_pair S f₄ f₄
    have u1 := box_self_le_l2sq_sq S f₁
    have u2 := box_self_le_l2sq_sq S f₂
    have u3 := box_self_le_l2sq_sq S f₃
    have u4 := box_self_le_l2sq_sq S f₄
    have : ‖box S f₁ f₂ f₃ f₄‖ ^ 4 ≤ C ^ 4 := by
      rw [hC4]
      refine h.trans ?_
      gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hC0 (by norm_num)).1 this
  rw [val_eq_expect_box]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  exact Finset.expect_le Finset.univ_nonempty (fun S _ => hS S)

/-- composing two swaps: the coin vectors add (xor) -/
def xorE (c : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun b := fun i => xor (b i) (c i)
  invFun b := fun i => xor (b i) (c i)
  left_inv b := by
    funext i
    show xor (xor (b i) (c i)) (c i) = b i
    cases b i <;> cases c i <;> rfl
  right_inv b := by
    funext i
    show xor (xor (b i) (c i)) (c i) = b i
    cases b i <;> cases c i <;> rfl

lemma swapL_swapL_swapR (b c : ι → Bool) (x y : ι → α) :
    swapL b (swapL c x y) (swapR c x y) = swapL (fun i => xor (b i) (c i)) x y := by
  funext i; cases hb : b i <;> cases hc : c i <;> simp [swapL, swapR, hb, hc]

lemma swapR_swapL_swapR (b c : ι → Bool) (x y : ι → α) :
    swapR b (swapL c x y) (swapR c x y) = swapR (fun i => xor (b i) (c i)) x y := by
  funext i; cases hb : b i <;> cases hc : c i <;> simp [swapL, swapR, hb, hc]

/-- the conditional expectation of `f g` over the swap of `(x, y)` -/
def swapU (f g : (ι → α) → ℂ) (x y : ι → α) : ℂ :=
  𝔼 b : ι → Bool, f (swapL b x y) * g (swapR b x y)

lemma swapU_swap (f g : (ι → α) → ℂ) (c : ι → Bool) (x y : ι → α) :
    swapU f g (swapL c x y) (swapR c x y) = swapU f g x y := by
  simp only [swapU, swapL_swapL_swapR, swapR_swapL_swapR]
  exact (Fintype.expect_equiv (xorE c) (fun b => f (swapL (fun i => xor (b i) (c i)) x y) *
    g (swapR (fun i => xor (b i) (c i)) x y)) (fun b => f (swapL b x y) * g (swapR b x y))
    (fun b => rfl))

/-- `eq:iden`. -/
lemma val_eq_expect_swap_swap (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      (𝔼 b : ι → Bool, f₁ (swapL b x y) * f₂ (swapR b x y)) *
        (𝔼 b : ι → Bool, star (f₃ (swapL b x y) * f₄ (swapR b x y))) := by
  have hG : ∀ x y : ι → α, (𝔼 b : ι → Bool, star (f₃ (swapL b x y) * f₄ (swapR b x y))) =
      star (swapU f₃ f₄ x y) := fun x y => by
    rw [swapU, star_expect]
  simp only [hG]
  have hA : val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (swapU f₃ f₄ x y) := by
    simp only [val, swapU, star_expect]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun b _ => ?_)
    simp only [star_mul']
    ring
  have hB : ∀ c : ι → Bool, (𝔼 x : ι → α, 𝔼 y : ι → α, f₁ x * f₂ y * star (swapU f₃ f₄ x y)) =
      𝔼 x : ι → α, 𝔼 y : ι → α,
        f₁ (swapL c x y) * f₂ (swapR c x y) * star (swapU f₃ f₄ x y) := fun c => by
    rw [← expect_expect_swap c (fun x y => f₁ x * f₂ y * star (swapU f₃ f₄ x y))]
    simp only [swapU_swap]
  have hC : (𝔼 x : ι → α, 𝔼 y : ι → α, f₁ x * f₂ y * star (swapU f₃ f₄ x y)) =
      𝔼 c : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
        f₁ (swapL c x y) * f₂ (swapR c x y) * star (swapU f₃ f₄ x y) := by
    rw [Finset.expect_congr rfl (fun c _ => (hB c).symm), Fintype.expect_const]
  rw [hA, hC, Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [Finset.expect_mul]

lemma val_pair_eq_expect_norm_sq (f g : (ι → α) → ℂ) :
    val f g f g = ((𝔼 x : ι → α, 𝔼 y : ι → α, ‖swapU f g x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [val_eq_expect_swap_swap, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  have hG : (𝔼 b : ι → Bool, star (f (swapL b x y) * g (swapR b x y))) =
      star (swapU f g x y) := by rw [swapU, star_expect]
  rw [hG, Complex.ofReal_pow]
  have := Complex.mul_conj' (swapU f g x y)
  rw [Complex.star_def, swapU]
  exact this

/-- Lemma `cs1`, eq:part1. -/
lemma val_sq_le (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ^ 2 ≤ (val f₁ f₂ f₁ f₂).re * (val f₃ f₄ f₃ f₄).re := by
  have h := norm_expect_expect_mul_sq_le (fun x y : ι → α => swapU f₁ f₂ x y)
    (fun x y : ι → α => star (swapU f₃ f₄ x y))
  have e : val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      swapU f₁ f₂ x y * star (swapU f₃ f₄ x y) := by
    rw [val_eq_expect_swap_swap]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
    rw [swapU, swapU, star_expect]
  rw [e, val_pair_eq_expect_norm_sq, val_pair_eq_expect_norm_sq, Complex.ofReal_re,
    Complex.ofReal_re]
  simpa only [norm_star] using h

/-- Lemma `cs1`, eq:part2. -/
lemma val_pair_sq_le (f₁ f₂ : (ι → α) → ℂ) :
    (val f₁ f₂ f₁ f₂).re ^ 2 ≤ (val f₁ f₁ f₁ f₁).re * (val f₂ f₂ f₂ f₂).re := by
  rw [val_pair_re_eq, val_pair_re_eq, val_pair_re_eq]
  have hr : ∀ S : Finset ι, (box S f₁ f₂ f₁ f₂).re ≤
      Real.sqrt (box S f₁ f₁ f₁ f₁).re * Real.sqrt (box S f₂ f₂ f₂ f₂).re := fun S => by
    rw [← Real.sqrt_mul (box_re_nonneg_pair S f₁ f₁)]
    exact Real.le_sqrt_of_sq_le (box_pair_sq_le S f₁ f₂)
  have h0 : 0 ≤ 𝔼 S : Finset ι, (box S f₁ f₂ f₁ f₂).re :=
    Finset.expect_nonneg (fun S _ => box_re_nonneg_pair S f₁ f₂)
  calc (𝔼 S : Finset ι, (box S f₁ f₂ f₁ f₂).re) ^ 2
      ≤ (𝔼 S : Finset ι, Real.sqrt (box S f₁ f₁ f₁ f₁).re *
          Real.sqrt (box S f₂ f₂ f₂ f₂).re) ^ 2 :=
        pow_le_pow_left₀ h0 (Finset.expect_le_expect (fun S _ => hr S)) 2
    _ ≤ (𝔼 S : Finset ι, Real.sqrt (box S f₁ f₁ f₁ f₁).re ^ 2) *
          𝔼 S : Finset ι, Real.sqrt (box S f₂ f₂ f₂ f₂).re ^ 2 :=
        Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        simp only [Real.sq_sqrt (box_re_nonneg_pair _ _ _)]

/-- The swap norm `val(f)^{1/4}`. -/
def swapNorm (f : (ι → α) → ℂ) : ℝ := ((val f f f f).re) ^ (1 / 4 : ℝ)

lemma swapNorm_nonneg (f : (ι → α) → ℂ) : 0 ≤ swapNorm f :=
  Real.rpow_nonneg (val_re_nonneg_pair f f) _

lemma swapNorm_pow_four (f : (ι → α) → ℂ) : swapNorm f ^ 4 = (val f f f f).re := by
  rw [swapNorm, ← Real.rpow_natCast, ← Real.rpow_mul (val_re_nonneg_pair f f)]
  norm_num

/-- the four-slot bound by the swap norms -/
lemma norm_val_le_swapNorm (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ≤ swapNorm f₁ * swapNorm f₂ * swapNorm f₃ * swapNorm f₄ := by
  have pair : ∀ g h : (ι → α) → ℂ,
      (val g h g h).re ≤ (swapNorm g * swapNorm h) ^ 2 := fun g h => by
    have h1 := val_pair_sq_le g h
    rw [← swapNorm_pow_four g, ← swapNorm_pow_four h] at h1
    have hg := swapNorm_nonneg g
    have hh := swapNorm_nonneg h
    have h2 : (val g h g h).re ^ 2 ≤ ((swapNorm g * swapNorm h) ^ 2) ^ 2 := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact (sq_le_sq₀ (val_re_nonneg_pair g h) (sq_nonneg _)).1 h2
  have h := val_sq_le f₁ f₂ f₃ f₄
  have n1 := swapNorm_nonneg f₁
  have n2 := swapNorm_nonneg f₂
  have n3 := swapNorm_nonneg f₃
  have n4 := swapNorm_nonneg f₄
  have hb : ‖val f₁ f₂ f₃ f₄‖ ^ 2 ≤ (swapNorm f₁ * swapNorm f₂ * swapNorm f₃ * swapNorm f₄) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ (swapNorm f₁ * swapNorm f₂) ^ 2 * (swapNorm f₃ * swapNorm f₄) ^ 2 :=
          mul_le_mul (pair f₁ f₂) (pair f₃ f₄) (val_re_nonneg_pair f₃ f₄) (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg n1 n2) n3) n4)).1 hb

/- ### Multilinearity of `val` -/

lemma val_add₁ (f g f₂ f₃ f₄ : (ι → α) → ℂ) :
    val (f + g) f₂ f₃ f₄ = val f f₂ f₃ f₄ + val g f₂ f₃ f₄ := by
  simp only [val, Pi.add_apply, Finset.expect_add_distrib, add_mul]

lemma val_add₂ (f₁ f g f₃ f₄ : (ι → α) → ℂ) :
    val f₁ (f + g) f₃ f₄ = val f₁ f f₃ f₄ + val f₁ g f₃ f₄ := by
  simp only [val, Pi.add_apply, mul_add, add_mul, Finset.expect_add_distrib]

lemma val_add₃ (f₁ f₂ f g f₄ : (ι → α) → ℂ) :
    val f₁ f₂ (f + g) f₄ = val f₁ f₂ f f₄ + val f₁ f₂ g f₄ := by
  simp only [val, Pi.add_apply, star_add, mul_add, add_mul, Finset.expect_add_distrib]

lemma val_add₄ (f₁ f₂ f₃ f g : (ι → α) → ℂ) :
    val f₁ f₂ f₃ (f + g) = val f₁ f₂ f₃ f + val f₁ f₂ f₃ g := by
  simp only [val, Pi.add_apply, star_add, mul_add, Finset.expect_add_distrib]

/-- `val` is additive in each slot, packaged as additive homomorphisms. -/
def valHom₁ (f₂ f₃ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f f₂ f₃ f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₁ f g f₂ f₃ f₄

def valHom₂ (f₁ f₃ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f f₃ f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₂ f₁ f g f₃ f₄

def valHom₃ (f₁ f₂ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f₂ f f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₃ f₁ f₂ f g f₄

def valHom₄ (f₁ f₂ f₃ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f₂ f₃ f
  map_zero' := by simp [val]
  map_add' f g := val_add₄ f₁ f₂ f₃ f g

lemma val_sum_four (u : Fin 2 → (ι → α) → ℂ) :
    val (∑ a, u a) (∑ a, u a) (∑ a, u a) (∑ a, u a) =
      ∑ a, ∑ b, ∑ c, ∑ d, val (u a) (u b) (u c) (u d) := by
  have e1 := map_sum (valHom₁ (∑ a, u a) (∑ a, u a) (∑ a, u a)) u Finset.univ
  simp only [valHom₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e1
  rw [e1]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have e2 := map_sum (valHom₂ (u a) (∑ a, u a) (∑ a, u a)) u Finset.univ
  simp only [valHom₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e2
  rw [e2]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have e3 := map_sum (valHom₃ (u a) (u b) (∑ a, u a)) u Finset.univ
  simp only [valHom₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e3
  rw [e3]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have e4 := map_sum (valHom₄ (u a) (u b) (u c)) u Finset.univ
  simp only [valHom₄, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e4
  exact e4

/-- Corollary `norm` (l.648-651): triangle inequality, homogeneity, definiteness. -/
lemma swapNorm_add_le (f g : (ι → α) → ℂ) : swapNorm (f + g) ≤ swapNorm f + swapNorm g := by
  have hs0 := swapNorm_nonneg f
  have hs1 := swapNorm_nonneg g
  let u : Fin 2 → (ι → α) → ℂ := ![f, g]
  have hu : f + g = ∑ a, u a := by simp [u, Fin.sum_univ_two]
  have hnorm : (val (f + g) (f + g) (f + g) (f + g)).re ≤ (swapNorm f + swapNorm g) ^ 4 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hu, val_sum_four]
    calc ‖∑ a, ∑ b, ∑ c, ∑ d, val (u a) (u b) (u c) (u d)‖
        ≤ ∑ a, ∑ b, ∑ c, ∑ d, ‖val (u a) (u b) (u c) (u d)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
          exact norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
            swapNorm (u a) * swapNorm (u b) * swapNorm (u c) * swapNorm (u d) := by
          gcongr with a _ b _ c _ d _
          exact norm_val_le_swapNorm _ _ _ _
      _ = (swapNorm f + swapNorm g) ^ 4 := by
          simp only [Fin.sum_univ_two, u]
          simp
          ring
  have h4 : swapNorm (f + g) ^ 4 ≤ (swapNorm f + swapNorm g) ^ 4 := by
    rw [swapNorm_pow_four]; exact hnorm
  exact (pow_le_pow_iff_left₀ (swapNorm_nonneg _) (add_nonneg hs0 hs1) (by norm_num)).1 h4

lemma val_smul_four (c : ℂ) (f : (ι → α) → ℂ) :
    val (c • f) (c • f) (c • f) (c • f) = ((‖c‖ ^ 4 : ℝ) : ℂ) * val f f f f := by
  have hK : ((‖c‖ ^ 4 : ℝ) : ℂ) = (c * star c) * (c * star c) := by
    have := Complex.mul_conj' c
    rw [Complex.star_def, this]
    push_cast
    ring
  rw [hK, val, val, Finset.mul_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun b _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma swapNorm_smul (c : ℂ) (f : (ι → α) → ℂ) : swapNorm (c • f) = ‖c‖ * swapNorm f := by
  have hre : (val (c • f) (c • f) (c • f) (c • f)).re = ‖c‖ ^ 4 * (val f f f f).re := by
    rw [val_smul_four, Complex.re_ofReal_mul]
  rw [swapNorm, hre, Real.mul_rpow (by positivity) (val_re_nonneg_pair f f)]
  congr 1
  rw [one_div]
  exact_mod_cast Real.pow_rpow_inv_natCast (norm_nonneg c) (by norm_num : (4 : ℕ) ≠ 0)

lemma box_empty_self (f : (ι → α) → ℂ) : box ∅ f f f f = ((l2sq f ^ 2 : ℝ) : ℂ) := by
  have hp : ∀ x y : ι → α, f x * f y * star (f x) * star (f y) =
      ((‖f x‖ ^ 2 * ‖f y‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    rw [show f x * f y * star (f x) * star (f y) = (f x * star (f x)) * (f y * star (f y)) by
      ring, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    push_cast
    ring
  simp only [box, Finset.piecewise_empty, hp]
  have h2 : l2sq f ^ 2 = 𝔼 x : ι → α, 𝔼 y : ι → α, (‖f x‖ ^ 2 * ‖f y‖ ^ 2) := by
    rw [sq, l2sq, Finset.expect_mul_expect]
  rw [h2, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Complex.ofReal_expect]

lemma swapNorm_eq_zero_iff (f : (ι → α) → ℂ) : swapNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hN : (val f f f f).re = 0 := by
      have := (Real.rpow_eq_zero (val_re_nonneg_pair f f) (by norm_num : (1 / 4 : ℝ) ≠ 0)).1 h
      exact this
    rw [val_pair_re_eq, Finset.expect_eq_zero_iff_of_nonneg
      (fun S _ => box_re_nonneg_pair S f f)] at hN
    have h0 := hN ∅ (Finset.mem_univ _)
    rw [box_empty_self, Complex.ofReal_re] at h0
    have hl : l2sq f = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
    have := (Fintype.expect_eq_zero_iff_of_nonneg (f := fun x : ι → α => ‖f x‖ ^ 2)
      (fun x => sq_nonneg _)).1 hl
    funext x
    have hx := congrFun this x
    simpa using hx
  · rintro rfl
    have : val (0 : (ι → α) → ℂ) 0 0 0 = 0 := by simp [val]
    rw [swapNorm, this]
    simp

end SwapNorm

end TrackB

end RestrictedPolynomials

end


section

/- Source module RestrictedPolynomials.TrackB.K6ToswapUniform -/
/- This file was adapted for Lean 4.33.1 from Michael Lacey’s restricted-polynomials-lean formalization. -/


/-
# Track B: the uniform-weight swap step (Supplement D)

Source: Supplement D (`thm:toswap-uniform` steps 1-5, `prop:uniform-weight` (c)).

Formalization choice: `ν_*` is produced by `k6pt_nuStar_exists` and enters `k6pt_toswap_uniform` as
a hypothesis `νs` with the mixture identity `hνs`; the coordinate type `ι` is an arbitrary finite
type; the exponent is `2 * k6ptN (k6ptR1 α) (k6ptR2 α)`.

`k6pt_swap_norm_step` carries the two extra hypotheses `hlab` and
`hmirror` (the printed statement is false without them); both are supplied by
`k6pt_mu_minus_uniform` (`k6pt_mirror_of_mu_minus_uniform`).
-/

section

open Finset
open scoped BigOperators
noncomputable section
namespace RestrictedPolynomials
namespace TrackB

section ToswapUniform
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/- ### private helpers -/
section Helpers

/-- weighted Cauchy-Schwarz -/
private lemma wcs {κ : Type} [Fintype κ] (π : FinProb κ) (u v : κ → ℝ) :
    (∑ k, π.prob k * (u k * v k)) ^ 2 ≤
      (∑ k, π.prob k * u k ^ 2) * ∑ k, π.prob k * v k ^ 2 := by
  have prod (k : κ) : (Real.sqrt (π.prob k)*u k)*(Real.sqrt (π.prob k)*v k) =
      π.prob k * (u k * v k) := by
    linear_combination u k*v k*(Real.mul_self_sqrt (π.nonneg k))
  have sqr (w : κ → ℝ) (k : κ) :
      (Real.sqrt (π.prob k)*w k)^2 = π.prob k*(w k)^2 := by
    rw [mul_pow,Real.sq_sqrt (π.nonneg k)]
  simpa only [prod,sqr] using Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun k => Real.sqrt (π.prob k)*u k) (fun k => Real.sqrt (π.prob k)*v k)

/-- the pushforward law -/
private def pushLaw {T X' : Type} [Fintype T] [Fintype X'] [DecidableEq X'] (π : FinProb T)
    (φ : T → X') : FinProb X' where
  prob a := ∑ t ∈ univ.filter (fun t => φ t = a), π.prob t
  nonneg a := Finset.sum_nonneg fun t _ => π.nonneg t
  sum_eq_one := by
    rw [Finset.sum_fiberwise univ φ π.prob]
    exact π.sum_eq_one

/-- the pushforward of a product law is the product of the pushforwards -/
private lemma pi_pushforward {T X' κ : Type} [Fintype T] [Fintype X'] [DecidableEq X']
    [Fintype κ] [DecidableEq κ] (π : FinProb T) (φ : T → X') (g : (κ → X') → ℝ) :
    ∑ q : κ → T, (π.pi κ).prob q * g (fun i => φ (q i)) =
      ∑ p : κ → X', ((pushLaw π φ).pi κ).prob p * g p := by
  have h1 : ∀ p : κ → X', ∑ q ∈ univ.filter (fun q : κ → T => (fun i => φ (q i)) = p),
      (π.pi κ).prob q = ((pushLaw π φ).pi κ).prob p := by
    intro p
    show _ = ∏ i, ∑ t ∈ univ.filter (fun t => φ t = p i), π.prob t
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp [Fintype.mem_piFinset, funext_iff]
  rw [← Finset.sum_fiberwise univ (fun q : κ → T => fun i => φ (q i))
    (fun q => (π.pi κ).prob q * g (fun i => φ (q i)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← h1 p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [(Finset.mem_filter.1 hq).2]

/-- symmetrization by a coordinatewise involution preserving the law -/
private lemma cexpect_involution {T κ : Type} [Fintype T] [Fintype κ] [DecidableEq κ]
    (π : FinProb T) (m : T → T) (hm : ∀ t, m (m t) = t) (hp : ∀ t, π.prob (m t) = π.prob t)
    (b : κ → Bool) (F : (κ → T) → ℂ) :
    (π.pi κ).cexpect F =
      (π.pi κ).cexpect (fun q => F (fun i => if b i then m (q i) else q i)) := by
  let Tb : (κ → T) → (κ → T) := fun q i => if b i then m (q i) else q i
  have hT : Function.Involutive Tb := by
    intro q
    funext i
    by_cases hb : b i <;> simp [Tb, hb, hm]
  have hP : ∀ q, (π.pi κ).prob (Tb q) = (π.pi κ).prob q := by
    intro q
    show ∏ i, π.prob (Tb q i) = ∏ i, π.prob (q i)
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : b i <;> simp [Tb, hb, hp]
  unfold FinProb.cexpect
  refine (Equiv.sum_comp hT.toPerm (fun q => (((π.pi κ).prob q : ℝ) : ℂ) * F q)).symm.trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  show (((π.pi κ).prob (Tb q) : ℝ) : ℂ) * F (Tb q) = _
  rw [hP]

/-- a mirror word of `w` if one exists, else `w` -/
private noncomputable def mirrorOf {V W : Type} (lab : W → Fin 3 → V) (w : W) : W := by
  classical
  exact if h : ∃ w', lab w' = ![lab w 2, lab w 1, lab w 0] then h.choose else w

private lemma mirrorOf_spec {V W : Type} (lab : W → Fin 3 → V) {w : W}
    (h : ∃ w', lab w' = ![lab w 2, lab w 1, lab w 0]) :
    lab (mirrorOf lab w) = ![lab w 2, lab w 1, lab w 0] := by
  unfold mirrorOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

private lemma mirrorOf_of_not {V W : Type} (lab : W → Fin 3 → V) {w : W}
    (h : ¬ ∃ w', lab w' = ![lab w 2, lab w 1, lab w 0]) : mirrorOf lab w = w := by
  unfold mirrorOf
  simp [h]

private lemma mirrorOf_invol {V W : Type} (lab : W → Fin 3 → V) (hlab : Function.Injective lab)
    (w : W) : mirrorOf lab (mirrorOf lab w) = w := by
  by_cases h : ∃ w', lab w' = ![lab w 2, lab w 1, lab w 0]
  · have h1 := mirrorOf_spec lab h
    have h2 : ∃ w'', lab w'' = ![lab (mirrorOf lab w) 2, lab (mirrorOf lab w) 1,
        lab (mirrorOf lab w) 0] := ⟨w, by rw [h1]; ext i; fin_cases i <;> simp⟩
    apply hlab
    rw [mirrorOf_spec lab h2, h1]
    ext i
    fin_cases i <;> simp
  · rw [mirrorOf_of_not lab h, mirrorOf_of_not lab h]

private lemma norm_cexpect_le {κ : Type} [Fintype κ] (π : FinProb κ) (G : κ → ℂ) :
    ‖π.cexpect G‖ ≤ ∑ k, π.prob k * ‖G k‖ := by
  unfold FinProb.cexpect
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (π.nonneg k)]

private lemma cexpect_ofReal {κ : Type} [Fintype κ] (π : FinProb κ) (r : κ → ℝ) :
    π.cexpect (fun k => ((r k : ℝ) : ℂ)) = ((∑ k, π.prob k * r k : ℝ) : ℂ) := by
  simp [FinProb.cexpect, Complex.ofReal_sum]

private lemma rpow_half_le_quarter_mul {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : x ^ 2 ≤ A * B) : x ^ (1 / 2 : ℝ) ≤ A ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
  have e : x ^ (1 / 2 : ℝ) = (x ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [e, ← Real.mul_rpow hA hB]
  exact Real.rpow_le_rpow (sq_nonneg _) h (by norm_num)

private lemma rpow_quarter_mul_self {V : ℝ} (hV : 0 ≤ V) :
    V ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ) = V ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_add' hV (by norm_num)]
  norm_num

end Helpers

/-- coordinate transport of a restriction (CSP_6 `#restriction-composition`, bookkeeping):
`(u ∘ φ^{⊗})_{I→w} = u_{I→φ∘w} ∘ φ^{⊗}`. -/
theorem k6pt_restrictFix_comp_coord {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : α → β) (I : Finset ι)
    (w : ↥I → α) (u : (ι → β) → ℂ) (y : ↥Iᶜ → α) :
    restrictFix I w (fun q => u fun i => φ (q i)) y =
      restrictFix I (fun j => φ (w j)) u (fun j => φ (y j)) := by
  unfold restrictFix glueFix
  show u _ = u _
  congr 1
  funext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Cauchy-Schwarz + Jensen of Step 5: `𝔼 a^{1/4} b^{1/4} ≤ (𝔼 a)^{1/4} (𝔼 b)^{1/4}`. -/
theorem k6pt_expect_rpow_quarter_mul_le {κ : Type} [Fintype κ] (π : FinProb κ) (a b : κ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ k, π.prob k * (a k ^ (1 / 4 : ℝ) * b k ^ (1 / 4 : ℝ)) ≤
      (∑ k, π.prob k * a k) ^ (1 / 4 : ℝ) * (∑ k, π.prob k * b k) ^ (1 / 4 : ℝ) := by
  have cs := wcs π
  have hq : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hh : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  -- Jensen for the square root
  have jen : ∀ c : κ → ℝ, (∀ k, 0 ≤ c k) →
      (∑ k, π.prob k * c k ^ (1 / 2 : ℝ)) ≤ (∑ k, π.prob k * c k) ^ (1 / 2 : ℝ) := by
    intro c hc
    have h1 := cs (fun k => c k ^ (1 / 2 : ℝ)) (fun _ => 1)
    have e1 : ∑ k, π.prob k * (c k ^ (1 / 2 : ℝ) * 1) = ∑ k, π.prob k * c k ^ (1 / 2 : ℝ) := by
      simp
    have e2 : ∑ k, π.prob k * (c k ^ (1 / 2 : ℝ)) ^ 2 = ∑ k, π.prob k * c k :=
      Finset.sum_congr rfl fun k _ => by rw [hh _ (hc k)]
    have e3 : ∑ k, π.prob k * (1 : ℝ) ^ 2 = 1 := by simp [π.sum_eq_one]
    rw [e1, e2, e3, mul_one] at h1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le h1
  have hL := cs (fun k => a k ^ (1 / 4 : ℝ)) (fun k => b k ^ (1 / 4 : ℝ))
  have e1 : ∑ k, π.prob k * (a k ^ (1 / 4 : ℝ)) ^ 2 = ∑ k, π.prob k * a k ^ (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun k _ => by rw [hq _ (ha k)]
  have e2 : ∑ k, π.prob k * (b k ^ (1 / 4 : ℝ)) ^ 2 = ∑ k, π.prob k * b k ^ (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun k _ => by rw [hq _ (hb k)]
  rw [e1, e2] at hL
  have hA := jen a ha
  have hB := jen b hb
  have hA0 : 0 ≤ ∑ k, π.prob k * a k ^ (1 / 2 : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (π.nonneg k) (Real.rpow_nonneg (ha k) _)
  have hB0 : 0 ≤ ∑ k, π.prob k * b k ^ (1 / 2 : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (π.nonneg k) (Real.rpow_nonneg (hb k) _)
  have hSa : 0 ≤ ∑ k, π.prob k * a k := Finset.sum_nonneg fun k _ => mul_nonneg (π.nonneg k) (ha k)
  have hSb : 0 ≤ ∑ k, π.prob k * b k := Finset.sum_nonneg fun k _ => mul_nonneg (π.nonneg k) (hb k)
  set R := (∑ k, π.prob k * a k) ^ (1 / 4 : ℝ) * (∑ k, π.prob k * b k) ^ (1 / 4 : ℝ) with hR
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hSa _) (Real.rpow_nonneg hSb _)
  have hR2 : R ^ 2 = (∑ k, π.prob k * a k) ^ (1 / 2 : ℝ) * (∑ k, π.prob k * b k) ^ (1 / 2 : ℝ) := by
    rw [hR, mul_pow, hq _ hSa, hq _ hSb]
  have : (∑ k, π.prob k * (a k ^ (1 / 4 : ℝ) * b k ^ (1 / 4 : ℝ))) ^ 2 ≤ R ^ 2 := by
    rw [hR2]
    exact hL.trans (mul_le_mul hA hB hB0 (Real.rpow_nonneg hSa _))
  by_contra hcon
  have hcon' := not_le.mp hcon
  nlinarith [this, hcon', hR0]

/-- Steps 3-4 of Thm toswap (symmetrization and norm): for an exchange-symmetric law `μm` with
uniform `(w₁, w₃)`-marginal, `|𝔼 u₁(w₁) conj u₂(w₂) u₃(w₃) G(y,z)| ≤ val(u₁,u₃,u₁,u₃)^{1/2}`
whenever `u₂` and `G` are `1`-bounded (Supplement D, Lemma muminus-props (3), (4), (I2b)).
The hypotheses `hlab` and `hmirror` are added (without them the statement is false). -/
theorem k6pt_swap_norm_step {W B C : Type} [Fintype W] [Fintype B] [Fintype C] [DecidableEq W]
    [DecidableEq B] [DecidableEq C] (lab : W → Fin 3 → X) (hlab : Function.Injective lab)
    (μm : FinProb (W × B × C))
    (hexch : ∀ (w w' : W) (y : B) (z : C), lab w' = ![lab w 2, lab w 1, lab w 0] →
      μm.prob (w', y, z) = μm.prob (w, y, z))
    (hmirror : ∀ (w : W) (y : B) (z : C), 0 < μm.prob (w, y, z) →
      ∃ w' : W, lab w' = ![lab w 2, lab w 1, lab w 0])
    (hunif : ∀ a b : X, ∑ p ∈ univ.filter (fun p : W × B × C => lab p.1 0 = a ∧ lab p.1 2 = b),
      μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2)
    {κ : Type} [Fintype κ] [DecidableEq κ] (u₁ u₂ u₃ : (κ → X) → ℂ) (hu₂ : ∀ x, ‖u₂ x‖ ≤ 1)
    (G : (κ → B) → (κ → C) → ℂ) (hG : ∀ y z, ‖G y z‖ ≤ 1) :
    ‖(μm.pi κ).cexpect fun q =>
        u₁ (fun i => lab (q i).1 0) * star (u₂ fun i => lab (q i).1 1) *
          u₃ (fun i => lab (q i).1 2) * G (fun i => (q i).2.1) (fun i => (q i).2.2)‖ ≤
      ((val u₁ u₃ u₁ u₃).re) ^ (1 / 2 : ℝ) := by
  classical
  -- the mirror involution and its properties
  let m : W × B × C → W × B × C := fun t => (mirrorOf lab t.1, t.2)
  have hm : ∀ t, m (m t) = t := fun t => by
    simp only [m, mirrorOf_invol lab hlab]
  have hmp : ∀ t, μm.prob (m t) = μm.prob t := by
    rintro ⟨w, y, z⟩
    by_cases h : ∃ w', lab w' = ![lab w 2, lab w 1, lab w 0]
    · exact hexch w _ y z (mirrorOf_spec lab h)
    · simp only [m, mirrorOf_of_not lab h]
  set F : (κ → W × B × C) → ℂ := fun q =>
    u₁ (fun i => lab (q i).1 0) * star (u₂ fun i => lab (q i).1 1) *
      u₃ (fun i => lab (q i).1 2) * G (fun i => (q i).2.1) (fun i => (q i).2.2) with hF
  let Tb : (κ → Bool) → (κ → W × B × C) → (κ → W × B × C) :=
    fun b q i => if b i then m (q i) else q i
  -- symmetrization
  have hΛ : (μm.pi κ).cexpect F =
      ∑ q, (((μm.pi κ).prob q : ℝ) : ℂ) * 𝔼 b : κ → Bool, F (Tb b q) := by
    calc (μm.pi κ).cexpect F = 𝔼 _b : κ → Bool, (μm.pi κ).cexpect F :=
          (Finset.expect_const univ_nonempty _).symm
      _ = 𝔼 b : κ → Bool, ∑ q, (((μm.pi κ).prob q : ℝ) : ℂ) * F (Tb b q) :=
          Finset.expect_congr rfl fun b _ => cexpect_involution μm m hm hmp b F
      _ = _ := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_expect]
  -- the pointwise bound on the support
  have hpt : ∀ q : κ → W × B × C, (μm.pi κ).prob q ≠ 0 →
      ‖𝔼 b : κ → Bool, F (Tb b q)‖ ≤
        ‖swapU u₁ u₃ (fun i => lab (q i).1 0) (fun i => lab (q i).1 2)‖ := by
    intro q hq
    have hq' : ∀ i, μm.prob (q i) ≠ 0 := by
      have : ∏ i, μm.prob (q i) ≠ 0 := hq
      exact fun i => (Finset.prod_ne_zero_iff.1 this) i (mem_univ i)
    have hmir : ∀ i, lab (mirrorOf lab (q i).1) =
        ![lab (q i).1 2, lab (q i).1 1, lab (q i).1 0] := fun i =>
      mirrorOf_spec lab (hmirror (q i).1 (q i).2.1 (q i).2.2
        (lt_of_le_of_ne (μm.nonneg _) (Ne.symm (hq' i))))
    have hL : ∀ b : κ → Bool, F (Tb b q) =
        (u₁ (swapL b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2)) *
          u₃ (swapR b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2))) *
        (star (u₂ fun i => lab (q i).1 1) *
          G (fun i => (q i).2.1) (fun i => (q i).2.2)) := by
      intro b
      have e0 : (fun i => lab (Tb b q i).1 0) =
          swapL b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2) := by
        funext i
        by_cases hb : b i <;> simp [Tb, m, swapL, hb, hmir i]
      have e1 : (fun i => lab (Tb b q i).1 1) = fun i => lab (q i).1 1 := by
        funext i
        by_cases hb : b i <;> simp [Tb, m, hb, hmir i]
      have e2 : (fun i => lab (Tb b q i).1 2) =
          swapR b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2) := by
        funext i
        by_cases hb : b i <;> simp [Tb, m, swapR, hb, hmir i]
      have e3 : (fun i => (Tb b q i).2.1) = fun i => (q i).2.1 := by
        funext i
        by_cases hb : b i <;> simp [Tb, m, hb]
      have e4 : (fun i => (Tb b q i).2.2) = fun i => (q i).2.2 := by
        funext i
        by_cases hb : b i <;> simp [Tb, m, hb]
      simp only [hF, e0, e1, e2, e3, e4]
      ring
    simp only [hL]
    rw [← Finset.expect_mul, norm_mul]
    have : ‖star (u₂ fun i => lab (q i).1 1) * G (fun i => (q i).2.1) (fun i => (q i).2.2)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hu₂ _) (hG _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
    calc ‖𝔼 b : κ → Bool, u₁ (swapL b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2)) *
          u₃ (swapR b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2))‖ * _
        ≤ ‖𝔼 b : κ → Bool, u₁ (swapL b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2)) *
          u₃ (swapR b (fun i => lab (q i).1 0) (fun i => lab (q i).1 2))‖ * 1 :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by rw [mul_one]; rfl
  -- the law of the pair of outer letters
  have hX : Nonempty X := by
    have : Nonempty (W × B × C) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := μm.sum_eq_one
      simp at this
    obtain ⟨t⟩ := this
    exact ⟨lab t.1 0⟩
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  let φ : W × B × C → X × X := fun t => (lab t.1 0, lab t.1 2)
  let ρ := pushLaw μm φ
  have hρ : ∀ a : X × X, ρ.prob a = 1 / (Fintype.card X : ℝ) ^ 2 := by
    rintro ⟨a, b⟩
    rw [← hunif a b]
    show ∑ t ∈ univ.filter (fun t => φ t = (a, b)), μm.prob t = _
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp [φ]
  set g : (κ → X × X) → ℝ := fun p => ‖swapU u₁ u₃ (fun i => (p i).1) (fun i => (p i).2)‖ with hg
  -- first bound: the norm is at most `∑ P g`
  have h1 : ‖(μm.pi κ).cexpect F‖ ≤ ∑ p : κ → X × X, (ρ.pi κ).prob p * g p := by
    rw [hΛ, ← pi_pushforward μm φ g]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((μm.pi κ).nonneg q)]
    by_cases hq : (μm.pi κ).prob q = 0
    · simp [hq]
    · exact mul_le_mul_of_nonneg_left (hpt q hq) ((μm.pi κ).nonneg q)
  -- second: Cauchy-Schwarz
  have h2 := wcs (ρ.pi κ) g (fun _ => 1)
  have hsq : ∑ p : κ → X × X, (ρ.pi κ).prob p * g p ^ 2 = (val u₁ u₃ u₁ u₃).re := by
    rw [val_pair_eq_expect_norm_sq, Complex.ofReal_re]
    have hpr : ∀ p : κ → X × X, (ρ.pi κ).prob p =
        (1 / (Fintype.card X : ℝ) ^ 2) ^ Fintype.card κ := by
      intro p
      show ∏ i, ρ.prob (p i) = _
      simp [hρ]
    simp_rw [hpr]
    rw [← Finset.mul_sum]
    have hS : ∑ p : κ → X × X, g p ^ 2 =
        ∑ x : κ → X, ∑ y : κ → X, ‖swapU u₁ u₃ x y‖ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow κ (fun _ => X) (fun _ => X)) _ _ (fun p => by simp [hg])
    rw [hS]
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_fun]
    push_cast
    field_simp
    have hc : ((1 : ℝ) / (Fintype.card X : ℝ) ^ 2) ^ Fintype.card κ *
        ((Fintype.card X : ℝ) ^ Fintype.card κ) ^ 2 = 1 := by
      rw [one_div, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 (Fintype.card κ)]
      exact inv_mul_cancel₀ (pow_ne_zero _ hcard.ne')
    rw [mul_right_comm, hc, one_mul]
  have h3 : (∑ p : κ → X × X, (ρ.pi κ).prob p * g p) ^ 2 ≤ (val u₁ u₃ u₁ u₃).re := by
    have e1 : ∑ p : κ → X × X, (ρ.pi κ).prob p * (g p * 1) = ∑ p : κ → X × X, (ρ.pi κ).prob p * g p := by
      simp
    have e3 : ∑ p : κ → X × X, (ρ.pi κ).prob p * (1 : ℝ) ^ 2 = 1 := by simp [(ρ.pi κ).sum_eq_one]
    rw [e1, e3, mul_one, hsq] at h2
    exact h2
  have hre : 0 ≤ (val u₁ u₃ u₁ u₃).re := val_re_nonneg_pair _ _
  rw [← Real.sqrt_eq_rpow]
  exact h1.trans (Real.le_sqrt_of_sq_le h3)

/-- the core of Thm toswap (uniform): the abstract form for a mixture `π = a₀ μm + (1-a₀) ν`. -/
private lemma toswap_core {W B C : Type} [Fintype W] [Fintype B] [Fintype C] [DecidableEq W]
    [DecidableEq B] [DecidableEq C] (lab : W → Fin 3 → X) (hlab : Function.Injective lab)
    (π μm ν : FinProb (W × B × C)) (νs : FinProb X) {a₀ : ℝ} (h0 : 0 ≤ a₀) (h1 : a₀ ≤ 1)
    (hdec : ∀ p, π.prob p = a₀ * μm.prob p + (1 - a₀) * ν.prob p)
    (hexch : ∀ (w w' : W) (y : B) (z : C), lab w' = ![lab w 2, lab w 1, lab w 0] →
      μm.prob (w', y, z) = μm.prob (w, y, z))
    (hmirror : ∀ (w : W) (y : B) (z : C), 0 < μm.prob (w, y, z) →
      ∃ w' : W, lab w' = ![lab w 2, lab w 1, lab w 0])
    (hunif : ∀ a b : X, ∑ p ∈ univ.filter (fun p : W × B × C => lab p.1 0 = a ∧ lab p.1 2 = b),
      μm.prob p = 1 / (Fintype.card X : ℝ) ^ 2)
    (hl0 : ∀ a : X, ∑ p ∈ univ.filter (fun p : W × B × C => lab p.1 0 = a), ν.prob p = νs.prob a)
    (hl2 : ∀ a : X, ∑ p ∈ univ.filter (fun p : W × B × C => lab p.1 2 = a), ν.prob p = νs.prob a)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ) (g' : (ι → B) → ℂ)
    (h' : (ι → C) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g' y‖ ≤ 1) (hh : ∀ z, ‖h' z‖ ≤ 1) :
    ‖(π.pi ι).cexpect (fun q => f (fun i => lab (q i).1 0) * star (f fun i => lab (q i).1 1) *
        f (fun i => lab (q i).1 2) * g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2))‖ ≤
      ((subsetExpect (1 - a₀) (by linarith) (by linarith) fun I =>
          (νs.pi ↥I).cexpect fun z => (((val (restrictFix I z f) (restrictFix I z f)
            (restrictFix I z f) (restrictFix I z f)).re : ℝ) : ℂ)).re) ^ (1 / 2 : ℝ) := by
  classical
  -- restriction of the integrand
  have hR : ∀ (I : Finset ι) (w : ↥I → W × B × C) (y' : ↥Iᶜ → W × B × C),
      restrictFix I w (fun q => f (fun i => lab (q i).1 0) * star (f fun i => lab (q i).1 1) *
        f (fun i => lab (q i).1 2) * g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2)) y' =
      restrictFix I (fun j => lab (w j).1 0) f (fun j => lab (y' j).1 0) *
        star (restrictFix I (fun j => lab (w j).1 1) f (fun j => lab (y' j).1 1)) *
        restrictFix I (fun j => lab (w j).1 2) f (fun j => lab (y' j).1 2) *
        (restrictFix I (fun j => (w j).2.1) g' (fun j => (y' j).2.1) *
          restrictFix I (fun j => (w j).2.2) h' (fun j => (y' j).2.2)) := by
    intro I w y'
    have e0 := k6pt_restrictFix_comp_coord (fun t : W × B × C => lab t.1 0) I w f y'
    have e1 := k6pt_restrictFix_comp_coord (fun t : W × B × C => lab t.1 1) I w f y'
    have e2 := k6pt_restrictFix_comp_coord (fun t : W × B × C => lab t.1 2) I w f y'
    have e3 := k6pt_restrictFix_comp_coord (fun t : W × B × C => t.2.1) I w g' y'
    have e4 := k6pt_restrictFix_comp_coord (fun t : W × B × C => t.2.2) I w h' y'
    rw [← e0, ← e1, ← e2, ← e3, ← e4]
    unfold restrictFix
    beta_reduce
    ring
  -- the Cauchy-Schwarz step for fixed `I` and `w`
  have hstep : ∀ (I : Finset ι) (w : ↥I → W × B × C),
      ‖(μm.pi ↥Iᶜ).cexpect (restrictFix I w (fun q => f (fun i => lab (q i).1 0) *
        star (f fun i => lab (q i).1 1) * f (fun i => lab (q i).1 2) *
        g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2)))‖ ≤
      ((val (restrictFix I (fun j => lab (w j).1 0) f) (restrictFix I (fun j => lab (w j).1 2) f)
        (restrictFix I (fun j => lab (w j).1 0) f)
        (restrictFix I (fun j => lab (w j).1 2) f)).re) ^ (1 / 2 : ℝ) := by
    intro I w
    have := k6pt_swap_norm_step (X := X) lab hlab μm hexch hmirror hunif (κ := ↥Iᶜ)
      (restrictFix I (fun j => lab (w j).1 0) f) (restrictFix I (fun j => lab (w j).1 1) f)
      (restrictFix I (fun j => lab (w j).1 2) f) (fun x => hf _)
      (fun y z => restrictFix I (fun j => (w j).2.1) g' y *
        restrictFix I (fun j => (w j).2.2) h' z)
      (fun y z => by
        rw [norm_mul]
        exact (mul_le_mul (hg _) (hh _) (norm_nonneg _) zero_le_one).trans (by norm_num))
    convert this using 3
    funext q
    rw [hR]
  -- bookkeeping
  let Φ : ∀ I : Finset ι, (↥I → X) → ℝ := fun I z => (val (restrictFix I z f) (restrictFix I z f)
    (restrictFix I z f) (restrictFix I z f)).re
  let Vf : Finset ι → ℝ := fun I => ∑ z, (νs.pi ↥I).prob z * Φ I z
  have hΦ0 : ∀ I z, 0 ≤ Φ I z := fun I z => val_re_nonneg_pair _ _
  have hVf0 : ∀ I, 0 ≤ Vf I := fun I =>
    Finset.sum_nonneg fun z _ => mul_nonneg ((νs.pi ↥I).nonneg z) (hΦ0 I z)
  have hpush : ∀ (I : Finset ι) (φ : W × B × C → X),
      (∀ a : X, ∑ p ∈ univ.filter (fun p : W × B × C => φ p = a), ν.prob p = νs.prob a) →
      ∑ w : ↥I → W × B × C, (ν.pi ↥I).prob w * Φ I (fun j => φ (w j)) = Vf I := by
    intro I φ hφ
    rw [pi_pushforward ν φ (Φ I)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    show ∏ i, (pushLaw ν φ).prob (z i) = ∏ i, νs.prob (z i)
    exact Finset.prod_congr rfl fun i _ => hφ (z i)
  have hinner : ∀ I : Finset ι, ‖(ν.pi ↥I).cexpect fun w => (μm.pi ↥Iᶜ).cexpect
      (restrictFix I w (fun q => f (fun i => lab (q i).1 0) * star (f fun i => lab (q i).1 1) *
        f (fun i => lab (q i).1 2) * g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2)))‖ ≤
      Vf I ^ (1 / 2 : ℝ) := by
    intro I
    refine (norm_cexpect_le _ _).trans ?_
    calc ∑ w, (ν.pi ↥I).prob w * ‖(μm.pi ↥Iᶜ).cexpect
          (restrictFix I w (fun q => f (fun i => lab (q i).1 0) * star (f fun i => lab (q i).1 1) *
            f (fun i => lab (q i).1 2) * g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2)))‖
        ≤ ∑ w, (ν.pi ↥I).prob w * (Φ I (fun j => lab (w j).1 0) ^ (1 / 4 : ℝ) *
            Φ I (fun j => lab (w j).1 2) ^ (1 / 4 : ℝ)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            ((hstep I w).trans (rpow_half_le_quarter_mul (val_re_nonneg_pair _ _) (hΦ0 _ _)
              (hΦ0 _ _) (val_pair_sq_le _ _))) ((ν.pi ↥I).nonneg w)
      _ ≤ (∑ w, (ν.pi ↥I).prob w * Φ I (fun j => lab (w j).1 0)) ^ (1 / 4 : ℝ) *
          (∑ w, (ν.pi ↥I).prob w * Φ I (fun j => lab (w j).1 2)) ^ (1 / 4 : ℝ) :=
          k6pt_expect_rpow_quarter_mul_le (ν.pi ↥I) _ _ (fun w => hΦ0 _ _) (fun w => hΦ0 _ _)
      _ = Vf I ^ (1 / 2 : ℝ) := by
          rw [hpush I (fun p => lab p.1 0) hl0, hpush I (fun p => lab p.1 2) hl2,
            rpow_quarter_mul_self (hVf0 I)]
  have hT : (subsetExpect (1 - a₀) (by linarith) (by linarith) fun I =>
      (νs.pi ↥I).cexpect fun z => (((val (restrictFix I z f) (restrictFix I z f)
        (restrictFix I z f) (restrictFix I z f)).re : ℝ) : ℂ)).re =
      ∑ s, ((bernoulli (1 - a₀) (by linarith) (by linarith)).pi ι).prob s * Vf (trueSet s) := by
    unfold subsetExpect
    simp only [cexpect_ofReal]
    rw [Complex.ofReal_re]
  have hVT0 : 0 ≤ ∑ s, ((bernoulli (1 - a₀) (by linarith) (by linarith)).pi ι).prob s *
      Vf (trueSet s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (((bernoulli (1 - a₀) (by linarith)
      (by linarith)).pi ι).nonneg s) (hVf0 _)
  rw [mixture_calculus h0 h1 π ν μm (fun a => by rw [hdec]; ring), hT]
  unfold subsetExpect
  refine (norm_cexpect_le _ _).trans ?_
  calc ∑ s, ((bernoulli (1 - a₀) (by linarith) (by linarith)).pi ι).prob s *
        ‖(ν.pi ↥(trueSet s)).cexpect fun w => (μm.pi ↥(trueSet s)ᶜ).cexpect
          (restrictFix (trueSet s) w (fun q => f (fun i => lab (q i).1 0) *
            star (f fun i => lab (q i).1 1) * f (fun i => lab (q i).1 2) *
            g' (fun i => (q i).2.1) * h' (fun i => (q i).2.2)))‖
      ≤ ∑ s, ((bernoulli (1 - a₀) (by linarith) (by linarith)).pi ι).prob s *
          (Vf (trueSet s) ^ (1 / 4 : ℝ) * Vf (trueSet s) ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          ((hinner _).trans (rpow_quarter_mul_self (hVf0 _)).ge) (((bernoulli (1 - a₀)
            (by linarith) (by linarith)).pi ι).nonneg s)
    _ ≤ _ := k6pt_expect_rpow_quarter_mul_le _ _ _ (fun s => hVf0 _) (fun s => hVf0 _)
    _ = _ := rpow_quarter_mul_self hVT0

/-- `ν_*` exists: `μ_x = (1 - α_*) ν_* + α_* U` with `ν_*` a probability measure (Prop.
uniform-weight (c)); the weight is `k6ptAlphaStar α`. -/
theorem k6pt_nuStar_exists (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support) {α : ℝ}
    (hα : 0 < α) (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) :
    ∃ νs : FinProb X, ∀ a, k6ptMargX μ a =
      (1 - k6ptAlphaStar α) * νs.prob a + k6ptAlphaStar α * (1 / (Fintype.card X : ℝ)) := by
  have hr₁ := one_le_k6ptR1 α
  have hr₂ := one_le_k6ptR2 α
  have hc₁ : 2 / α ≤ 2 ^ k6ptR1 α := by
    have := k6ptR1_spec hα
    linarith
  have hc₂ : 2 / α ^ 2 ^ k6ptR1 α ≤ 2 ^ k6ptR2 α := by
    have := k6ptR2_spec hα
    linarith
  have h₁ := k6pt_threshold_one μ hμ hα hatom hc₁
  have h₂ := k6pt_threshold_two μ hμ hα hatom hr₁ hc₂
  have hβ : 0 < α ^ k6ptN (k6ptR1 α) (k6ptR2 α) := pow_pos hα _
  obtain ⟨pt, μm, ν, h1, h2, h3, h4, hdec⟩ := k6pt_mu_minus_uniform μ hμ hr₁ hr₂ h₁ h₂ hβ
    (k6ptMuPlus_atom_ge μ hα hatom hr₁ hr₂)
  have hlaw := fun a => (k6pt_nu_letter_law μ hr₁ hr₂ μm ν hdec h4 a).1
  have ha1 : 0 < 1 - k6ptAlphaStar α := by linarith [k6ptAlphaStar_le_half α]
  refine ⟨⟨fun a => ∑ p ∈ univ.filter (fun p : K6ptSig μ (k6ptR1 α) hr₁ (k6ptR2 α) hr₂ ×
      K6ptGam μ (k6ptR1 α) hr₁ × K6ptPhi μ (k6ptR1 α) hr₁ (k6ptR2 α) hr₂ => p.1.1 0 = a),
      ν.prob p, fun a => Finset.sum_nonneg fun p _ => ν.nonneg p, ?_⟩, fun a => ?_⟩
  · rw [Finset.sum_fiberwise univ (fun p : K6ptSig μ (k6ptR1 α) hr₁ (k6ptR2 α) hr₂ ×
      K6ptGam μ (k6ptR1 α) hr₁ × K6ptPhi μ (k6ptR1 α) hr₁ (k6ptR2 α) hr₂ => p.1.1 0) ν.prob]
    exact ν.sum_eq_one
  · have := hlaw a
    show _ = (1 - k6ptAlphaStar α) * (∑ p ∈ _, ν.prob p) + _
    have e : k6ptAlphaStar α * (1 / (Fintype.card X : ℝ)) = k6ptAlphaStar α / (Fintype.card X : ℝ) := by
      ring
    rw [e]
    unfold k6ptAlphaStar at this ⊢
    linarith

/-- Thm toswap (uniform form): `𝔼_{I ∼_{1-α_*}, z ∼ ν_*^I} val(f_{I→z}) ≥ ε^{2N}`;
`α_* = k6ptAlphaStar α`, `N = k6ptN (k6ptR1 α) (k6ptR2 α)`, all functions on an arbitrary finite
coordinate type `ι`. -/
theorem k6pt_toswap_uniform (μ : FinProb (X × Y × Z)) (hμ : PairwiseConnected3 μ.support)
    {α : ℝ} (hα : 0 < α) (hatom : ∀ p ∈ μ.support, α ≤ μ.prob p) (νs : FinProb X)
    (hνs : ∀ a, k6ptMargX μ a =
      (1 - k6ptAlphaStar α) * νs.prob a + k6ptAlphaStar α * (1 / (Fintype.card X : ℝ)))
    {ε : ℝ} (hε : 0 < ε) (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℂ)
    (g : (ι → Y) → ℂ) (h : (ι → Z) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hh : ∀ z, ‖h z‖ ≤ 1)
    (hcorr : ε ≤ ‖(μ.pi ι).cexpect fun p =>
      f (fun i => (p i).1) * g (fun i => (p i).2.1) * h (fun i => (p i).2.2)‖) :
    ε ^ (2 * k6ptN (k6ptR1 α) (k6ptR2 α)) ≤
      (subsetExpect (1 - k6ptAlphaStar α) (by linarith [k6ptAlphaStar_le_half α])
        (by linarith [k6ptAlphaStar_pos hα]) fun I =>
          (νs.pi ↥I).cexpect fun z => (((val (restrictFix I z f) (restrictFix I z f)
            (restrictFix I z f) (restrictFix I z f)).re : ℝ) : ℂ)).re := by
  classical
  have hr₁ := one_le_k6ptR1 α
  have hr₂ := one_le_k6ptR2 α
  have hc₁ : 2 / α ≤ 2 ^ k6ptR1 α := by
    have := k6ptR1_spec hα
    linarith
  have hc₂ : 2 / α ^ 2 ^ k6ptR1 α ≤ 2 ^ k6ptR2 α := by
    have := k6ptR2_spec hα
    linarith
  have h₁ := k6pt_threshold_one μ hμ hα hatom hc₁
  have h₂ := k6pt_threshold_two μ hμ hα hatom hr₁ hc₂
  have hβ : 0 < α ^ k6ptN (k6ptR1 α) (k6ptR2 α) := pow_pos hα _
  obtain ⟨pt, μm, ν, h1, h2, h3, h4, hdec⟩ := k6pt_mu_minus_uniform μ hμ hr₁ hr₂ h₁ h₂ hβ
    (k6ptMuPlus_atom_ge μ hα hatom hr₁ hr₂)
  have hlaw := fun a => k6pt_nu_letter_law μ hr₁ hr₂ μm ν hdec h4 a
  have ha1 : 0 < 1 - k6ptAlphaStar α := by linarith [k6ptAlphaStar_le_half α]
  have hlet : ∀ (a : X) (S : ℝ),
      (1 - k6ptAlphaStar α) * S = k6ptMargX μ a - k6ptAlphaStar α / (Fintype.card X : ℝ) →
      S = νs.prob a := by
    intro a S hS
    have e : k6ptAlphaStar α * (1 / (Fintype.card X : ℝ)) =
        k6ptAlphaStar α / (Fintype.card X : ℝ) := by ring
    have := hνs a
    rw [e] at this
    exact mul_left_cancel₀ ha1.ne' (by linarith)
  have hl0 := fun a => hlet a _ (hlaw a).1
  have hl2 := fun a => hlet a _ (hlaw a).2
  obtain ⟨g', h', hg', hh', hb⟩ := k6pt_eq3path_eps μ hr₁ hr₂ ι f g h hf hg hh hε.le hcorr
  have hcore := toswap_core (fun w => w.1) Subtype.val_injective
    (k6ptMuPlus μ (k6ptR1 α) hr₁ (k6ptR2 α) hr₂) μm ν νs (a₀ := k6ptAlphaStar α)
    (k6ptAlphaStar_pos hα).le (by linarith [k6ptAlphaStar_le_half α]) hdec h3
    (k6pt_mirror_of_mu_minus_uniform μ hr₁ hr₂ pt μm h1 h2) h4
    hl0 hl2 f g' h' hf hg' hh'
  have hε' : 0 < ε ^ k6ptN (k6ptR1 α) (k6ptR2 α) := pow_pos hε _
  have hle := hb.trans hcore
  rw [← Real.sqrt_eq_rpow] at hle
  have := (Real.le_sqrt' hε').1 hle
  rw [pow_mul'] 
  exact this

end ToswapUniform

end TrackB
end RestrictedPolynomials
end

end

section

/- Source module GreenInputCorrelation -/
/- Tensorizing sampling kernels, marginalization, and deterministic maps of finite laws. -/
namespace GreenTensorLaw
open Finset
variable {ι A B : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]

def mass (p : A → ℝ) (a : ι → A) : ℝ := ∏ i, p (a i)
def kernel (K : A → B → ℝ) (a : ι → A) (b : ι → B) : ℝ := ∏ i, K (a i) (b i)

omit [Fintype B] in
theorem transport (p : A → ℝ) (q : B → ℝ) (K : A → B → ℝ)
    (h : ∀ b, (∑ a, p a * K a b) = q b) (b : ι → B) :
    (∑ a : ι → A, mass p a * kernel K a b) = mass q b := by
  classical
  unfold mass kernel
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => p a * K a (b i))]
  simp only [h]

theorem expected (p : A → ℝ) (q : B → ℝ) (K : A → B → ℝ)
    (h : ∀ b, (∑ a, p a * K a b) = q b) (F : (ι → B) → ℝ) :
    (∑ a : ι → A, mass p a * ∑ b, kernel K a b * F b) = ∑ b, mass q b * F b := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,transport p q K h]

theorem push [DecidableEq B] (p : A → ℝ) (q : B → ℝ) (T : A → B)
    (h : ∀ b, (∑ a, if T a = b then p a else 0) = q b) (F : (ι → B) → ℝ) :
    (∑ a : ι → A, mass p a * F (fun i => T (a i))) = ∑ b, mass q b * F b := by
  classical
  let K (a : A) (b : B) : ℝ := if T a = b then 1 else 0
  have step (b : B) : (∑ a, p a*K a b) = q b := by simpa [K,mul_ite] using h b
  have test (a : ι → A) : (∑ b, kernel K a b * F b) = F (fun i => T (a i)) := by
    have atom (b : ι → B) : kernel K a b = if (fun i => T (a i)) = b then 1 else 0 := by
      unfold kernel K
      simp only [Fintype.prod_ite_zero, Finset.prod_const_one,funext_iff]
    simp only [atom,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simpa only [test] using expected p q K step F

end GreenTensorLaw
namespace GreenTernaryInput
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB
abbrev F3 := ZMod 3
abbrev At := F3 × F3 × F3
def atoms : Finset At := {(0,0,0),(1,1,1),(2,2,2),(0,1,2),(1,2,0),(2,0,1)}
theorem six : atoms.card = 6 := by decide
noncomputable def law : FinProb At where
  prob t := if t∈atoms then 1/6 else 0
  nonneg t := by split <;> norm_num
  sum_eq_one := by
    simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const]
    have h : univ.filter (fun p => p ∈ atoms) = atoms := by ext; simp
    rw [h,six]
    norm_num

theorem support_iff (p : At) : p ∈ law.support ↔ p ∈ atoms := by
  change (if p∈atoms then (1:ℝ)/6 else 0) ≠ 0 ↔ _
  by_cases h : p∈atoms <;> simp [h]

theorem min_atom (p : At) (h : p ∈ law.support) : 1/6 ≤ law.prob p := by
  change _ ≤ if p∈atoms then (1:ℝ)/6 else 0
  rw [if_pos ((support_iff p).mp h)]

def coord (p : At) : Fin 3 → F3
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

def letter (i : Fin 3) : Tri F3 F3 F3 i ≃ F3 :=
  match i with
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | 2 => Equiv.refl _
theorem read_coord (p : At) (i : Fin 3) : letter i (Tri.ofProd p i) = coord p i := by
  fin_cases i <;> rfl

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
private theorem common : ∀ i j : Fin 3, i ≠ j → ∀ a b : F3,
    ∃ u ∈ atoms, ∃ v ∈ atoms,
      coord u i = a ∧ coord v i = b ∧ coord u j = coord v j := by decide

private theorem diagonal : ∀ a : F3, (a,a,a) ∈ atoms := by decide

private theorem bip_connected {A B : Type*} (a₀ : A) (G : SimpleGraph (A ⊕ B))
    (h : ∀ a b : A, ∃ r : B, G.Adj (.inl a) (.inr r) ∧ G.Adj (.inl b) (.inr r))
    (k : ∀ b : B, ∃ a : A, G.Adj (.inl a) (.inr b)) : G.Connected := by
  let _ : Nonempty (A ⊕ B) := ⟨.inl a₀⟩
  have left (a : A) : G.Reachable (.inl a₀) (.inl a) := by
    obtain ⟨r,u,v⟩ := h a₀ a
    exact u.reachable.trans v.reachable.symm
  have allv (x : A ⊕ B) : G.Reachable (.inl a₀) x := by
    cases x with
    | inl a => exact left a
    | inr b => obtain ⟨a,ha⟩ := k b; exact (left a).trans ha.reachable
  exact ⟨fun u v => (allv u).symm.trans (allv v)⟩

theorem connected : PairwiseConnected3 law.support := by
  intro i j hij
  let G := pairGraph (Tri.ofProd '' law.support) i j
  have edge (p : At) (hp : p∈atoms) :
      G.Adj (.inl (Tri.ofProd p i)) (.inr (Tri.ofProd p j)) :=
    ⟨by simp, Or.inl ⟨_,_,rfl,rfl,_,⟨p,(support_iff p).mpr hp,rfl⟩,rfl,rfl⟩⟩
  apply bip_connected ((letter i).symm 0) G
  · intro a b
    obtain ⟨u,hu,v,hv,e₁,e₂,e₃⟩ := common i j hij (letter i a) (letter i b)
    have l₁ := (letter i).injective ((read_coord u i).trans e₁)
    have l₂ := (letter i).injective ((read_coord v i).trans e₂)
    have r := (letter j).injective ((read_coord u j).trans (e₃.trans (read_coord v j).symm))
    refine ⟨Tri.ofProd u j,?_,?_⟩
    · simpa only [l₁] using edge u hu
    · simpa only [l₂,r] using edge v hv
  · intro b
    let a := letter j b
    have d : coord (a,a,a) j = a := by fin_cases j <;> rfl
    have db := (letter j).injective ((read_coord (a,a,a) j).trans d)
    exact ⟨_,db ▸ edge (a,a,a) (diagonal a)⟩


def sample (t : F3 × Bool) : At :=
  let d : F3 := if t.2 then 1 else 0
  (t.1,t.1+d,t.1+(2:ℕ) • d)

private theorem sample_fibers : ∀ v : At,
    (univ.filter (fun t : F3 × Bool => sample t = v)).card =
      if v∈atoms then 1 else 0 := by decide
private theorem first_fibers : ∀ a : F3,
    (atoms.filter (fun v => v.1 = a)).card = 2 := by decide

theorem source_push (v : At) :
    (∑ t : F3 × Bool, if sample t = v then (1:ℝ)/6 else 0) = law.prob v := by
  change _ = if v∈atoms then (1:ℝ)/6 else 0
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,sample_fibers]
  by_cases h : v∈atoms <;> simp [h]

theorem first_uniform (a : F3) : k6ptMargX law a = (1:ℝ)/3 := by
  unfold k6ptMargX
  change (∑ v ∈ univ.filter (fun p : At => p.1=a), if v∈atoms then (1:ℝ)/6 else 0) = _
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const]
  have rows : (univ.filter (fun p : At => p.1=a)).filter (·∈atoms) = atoms.filter (fun p => p.1=a) := by
    ext; simp [and_comm]
  rw [rows,first_fibers]
  norm_num

theorem uniform_sum (n : ℕ) (F : (Fin n → At) → ℝ) :
    (∑ w, (law.pi (Fin n)).prob w * F w) =
      (∑ x : Fin n → F3, ∑ b : Fin n → Bool, F (fun i => sample (x i,b i))) / (6:ℝ)^n := by
  classical
  have h := GreenTensorLaw.push (ι := Fin n) (fun _ : F3 × Bool => (1:ℝ)/6) law.prob sample source_push F
  change (∑ w, GreenTensorLaw.mass law.prob w * F w) = _
  rw [← h]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => F3) (fun _ => Bool)
  let A (t : (Fin n → F3) × (Fin n → Bool)) := F (fun i => sample (t.1 i,t.2 i))
  have eSum : (∑ v : Fin n → F3 × Bool, F (fun i => sample (v i))) =
      ∑ x : Fin n → F3, ∑ b : Fin n → Bool, F (fun i => sample (x i,b i)) := by
    calc _ = ∑ v, A (e v) := rfl
         _ = ∑ t, A t := e.sum_comp A
         _ = _ := Fintype.sum_prod_type A
  simp only [GreenTensorLaw.mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    one_mul,inv_pow,← Finset.mul_sum,eSum,div_eq_mul_inv,mul_comm]

theorem progression_correlation (n : ℕ) (f g h : (Fin n → F3) → ℝ) :
    ((law.pi (Fin n)).cexpect fun v => (f (fun i => (v i).1) : ℂ) *
       (g (fun i => (v i).2.1) : ℂ) * (h (fun i => (v i).2.2) : ℂ)) =
     (((∑ x : Fin n → F3, ∑ b : Fin n → Bool,
        f x * g (x + fun i => if b i then 1 else 0) *
        h (x + 2 • fun i => if b i then 1 else 0)) / (6:ℝ)^n : ℝ) : ℂ) := by
  unfold FinProb.cexpect
  push_cast
  have H := congrArg (fun a : ℝ => (a:ℂ))
    (uniform_sum n (fun w => f (fun i => (w i).1)*g (fun i => (w i).2.1)*h (fun i => (w i).2.2)))
  push_cast at H
  exact H


end GreenTernaryInput

end

section

/- Source module GreenRestrictionDictionary -/
namespace GreenRestrictionDictionary
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB
open scoped BigOperators
abbrev X := ZMod 3
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def masks : (ι → Bool) ≃ Finset ι where
  toFun := trueSet
  invFun s i := decide (i ∈ s)
  left_inv f := by funext i; cases h : f i <;> simp [trueSet,h]
  right_inv s := by ext; simp [trueSet]

theorem bernoulli_sum (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (F : Finset ι → ℂ) :
    subsetExpect q h0 h1 F =
    ∑ j : Finset ι, ((q^j.card*(1-q)^jᶜ.card : ℝ):ℂ) * F j := by
  classical
  have prob (s : ι → Bool) : ((bernoulli q h0 h1).pi ι).prob s =
      q^(trueSet s).card * (1-q)^(trueSet s)ᶜ.card := by
    change (∏ i, if s i = true then q else 1-q) = _
    rw [Finset.prod_ite]
    have co : (univ.filter fun i => ¬s i = true) = (trueSet s)ᶜ := by ext; simp [trueSet]
    simp only [Finset.prod_const,co]
    rfl
  unfold subsetExpect FinProb.cexpect
  simp_rw [prob]
  exact masks.sum_comp (fun j : Finset ι => ((q^j.card*(1-q)^jᶜ.card : ℝ):ℂ) * F j)

/-- A uniform full vector restricts uniformly to every subset, with zero coordinates allowed. -/
theorem avg_subtype (J : Finset ι) {K : Type*} [Semifield K] [CharZero K]
    (A : (J → X) → K) :
    (𝔼 z : ι → X, A (fun i => z i)) = 𝔼 v, A v := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ J) (fun _ => X)
  calc _ = 𝔼 p : (J → X) × ({i : ι // i ∉ J} → X), A p.1 :=
           Finset.expect_equiv e (by simp) (fun _ _ => rfl)
       _ = _ := by
           rw [← Finset.univ_product_univ,Finset.expect_product]
           simp only [Fintype.expect_const]

theorem uniform_words {κ : Type*} [Fintype κ] [DecidableEq κ] (F : (κ → X) → ℂ) :
    ((FinProb.uniform (α := X)).pi κ).cexpect F = 𝔼 w, F w := by
  classical
  unfold FinProb.cexpect FinProb.pi FinProb.uniform
  rw [Fintype.expect_eq_sum_div_card]
  simp [Finset.prod_const,← Finset.mul_sum,ZMod.card,div_eq_inv_mul]



end GreenRestrictionDictionary
end

section

namespace GreenSwapDictionary
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB GreenRestrictionDictionary
open scoped BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem average_sub {A : Type} [Fintype A] [Nonempty A] (J : Finset ι)
    (F : (J → A) → ℝ) : (𝔼 z : ι → A, F (fun i => z i)) = 𝔼 v, F v := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ J) (fun _ => A)
  calc _ = 𝔼 p : (J → A) × ({i : ι // i ∉ J} → A), F p.1 :=
           Finset.expect_equiv e (by simp) (fun _ _ => rfl)
       _ = _ := by
           rw [← Finset.univ_product_univ,Finset.expect_product]
           simp only [Fintype.expect_const]

def patch (J : Finset ι) (z x : ι → X) (i : ι) := if i∈J then x i else z i
def four (f : (ι → X) → ℝ) (J : Finset ι) (z x y : ι → X) (s : ι → Bool) :=
  f (patch J z x)*f (patch J z y)*f (patch J z (swapL s x y))*f (patch J z (swapR s x y))

private theorem native_val (I : Finset ι) (v : I → X) (f : (ι → X) → ℝ) :
    let F := restrictFix I v (fun w => (f w:ℂ))
    (val F F F F).re =
      𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ι → Bool,
        f (glueFix I v (fun i => x i))*f (glueFix I v (fun i => y i))*
        f (glueFix I v (fun i => swapL s x y i))*f (glueFix I v (fun i => swapR s x y i)) := by
  classical
  let H (x y : ↥Iᶜ → X) (s : ↥Iᶜ → Bool) :=
    f (glueFix I v x)*f (glueFix I v y)*f (glueFix I v (swapL s x y))*f (glueFix I v (swapR s x y))
  have localval :
      let F := restrictFix I v (fun w => (f w:ℂ))
      val F F F F = ((𝔼 x, 𝔼 y, 𝔼 s, H x y s : ℝ):ℂ) := by
    simp [TrackB.val,H,restrictFix,Complex.ofReal_expect,Complex.ofReal_mul]
  dsimp only at localval ⊢
  rw [localval,Complex.ofReal_re]
  symm
  calc _ = 𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ↥Iᶜ → Bool,
                  H (fun i => x i) (fun i => y i) s := by
             apply Finset.expect_congr rfl; intro x _
             apply Finset.expect_congr rfl; intro y _
             exact average_sub Iᶜ (H (fun i => x i) (fun i => y i))
       _ = 𝔼 x : ι → X, 𝔼 y : ↥Iᶜ → X, 𝔼 s, H (fun i => x i) y s := by
             apply Finset.expect_congr rfl; intro x _
             exact average_sub Iᶜ (fun y => 𝔼 s, H (fun i => x i) y s)
       _ = _ := average_sub Iᶜ (fun x => 𝔼 y, 𝔼 s, H x y s)

theorem frozen_box (I : Finset ι) (f : (ι → X) → ℝ) :
    (((FinProb.uniform (α := X)).pi ↥I).cexpect (fun v =>
      let F := restrictFix I v (fun w => (f w:ℂ))
      ((val F F F F).re : ℂ))).re =
    𝔼 z : ι → X, 𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ι → Bool, four f Iᶜ z x y s := by
  rw [uniform_words,← Complex.ofReal_expect,Complex.ofReal_re]
  rw [← GreenRestrictionDictionary.avg_subtype I]
  apply Finset.expect_congr rfl
  intro z _
  rw [native_val]
  have glue (x : ι → X) : glueFix I (fun i => z i) (fun i => x i) = patch Iᶜ z x := by
    funext i; by_cases hi : i∈I <;> simp [glueFix,patch,hi]
  simp only [four,glue]

def numerator (n : ℕ) (f : (Fin n → X) → ℝ) (J : Finset (Fin n)) :=
  ∑ z, ∑ x, ∑ y, ∑ s, four f J z x y s

private theorem count_box (n : ℕ) (f : (Fin n → X) → ℝ) (j : Finset (Fin n)) :
    (𝔼 z, 𝔼 x, 𝔼 y, 𝔼 s, four f j z x y s) = numerator n f j / (54:ℝ)^n := by
  unfold numerator
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,← Finset.sum_div,div_div]
  rw [show (54:ℝ) = 2*3*3*3 by norm_num]
  simp only [mul_pow,mul_assoc]

theorem exact_box (α : ℝ) (ha : 0 ≤ α) (h1 : α ≤ 1) (n : ℕ) (f : (Fin n → X) → ℝ) :
    (subsetExpect (1-α) (by linarith) (by linarith) (fun I =>
      ((FinProb.uniform (α := X)).pi ↥I).cexpect (fun v =>
        let F := restrictFix I v (fun w => (f w:ℂ)); ((val F F F F).re : ℂ)))).re =
    ∑ J : Finset (Fin n), α^J.card*(1-α)^(n-J.card)*(numerator n f J/(54:ℝ)^n) := by
  rw [subsetExpect_compl,bernoulli_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [sub_sub_cancel,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Finset.card_compl,Fintype.card_fin]
  rw [frozen_box,compl_compl,count_box]

end GreenSwapDictionary

end
section

/- The path-to-swap hypothesis of the pending Green 17 local inverse reduction. -/
namespace GreenTernaryPathResult
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB GreenRestrictionDictionary GreenSwapDictionary
set_option maxHeartbeats 1000000 in
theorem path_to_swap : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H1 := by
  let γ : ℝ := 1/6
  have hγ : 0 < γ := by norm_num [γ]
  let α := k6ptAlphaStar γ
  have ha : 0 < α := k6ptAlphaStar_pos hγ
  have h1 : α ≤ 1 := (k6ptAlphaStar_le_half γ).trans (by norm_num)
  let D := 2 * k6ptN (k6ptR1 γ) (k6ptR2 γ)
  have hd : 0 < D := by dsimp [D,k6ptN]; positivity
  refine ⟨α,ha,h1,1,zero_lt_one,D,hd,?_⟩
  intro n f g h hf hg hh
  let c : ℝ := (∑ x : Fin n → X, ∑ b : Fin n → Bool, f x*g (x + fun i => if b i then 1 else 0)*
    h (x + 2 • fun i => if b i then 1 else 0))/(6:ℝ)^n
  change 1*|c|^D ≤ ∑ J : Finset (Fin n), α^J.card*(1-α)^(n-J.card)*(numerator n f J/(54:ℝ)^n)
  rw [one_mul,← exact_box α ha.le h1 n f]
  have formula (a : X) : k6ptMargX GreenTernaryInput.law a =
      (1-α)*(FinProb.uniform (α := X)).prob a + α*(1/(Fintype.card X:ℝ)) := by
    rw [GreenTernaryInput.first_uniform]
    change 1/3 = (1-α)*(1/(Fintype.card X:ℝ))+α*(1/(Fintype.card X:ℝ))
    simp only [ZMod.card,Nat.cast_ofNat]
    ring
  by_cases cz : 0 < |c|
  · have cb (v : (Fin n → X) → ℝ) (b : ∀ x, |v x| ≤ 1) :
        ∀ x, ‖(v x:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using b
    apply k6pt_toswap_uniform GreenTernaryInput.law GreenTernaryInput.connected hγ
      GreenTernaryInput.min_atom FinProb.uniform formula cz (Fin n)
      (fun x => (f x:ℂ)) (fun y => (g y:ℂ)) (fun z => (h z:ℂ)) (cb f hf) (cb g hg) (cb h hh)
    rw [GreenTernaryInput.progression_correlation,Complex.norm_real,Real.norm_eq_abs]
  · have e := le_antisymm (le_of_not_gt cz) (abs_nonneg c)
    rw [e,zero_pow hd.ne',subsetExpect,FinProb.cexpect,Complex.re_sum]
    apply Finset.sum_nonneg
    intro s _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply mul_nonneg (FinProb.nonneg _ _)
    unfold FinProb.cexpect
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro z _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
    exact mul_nonneg (FinProb.nonneg _ _) (val_re_nonneg_pair _ _)

end GreenTernaryPathResult

end

theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H1 := GreenTernaryPathResult.path_to_swap
