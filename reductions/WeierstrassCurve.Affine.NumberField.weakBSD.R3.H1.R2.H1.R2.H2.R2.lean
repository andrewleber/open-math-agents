import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

/-! A finite Riesz-mean criterion for holomorphic continuation. The unsigned
coefficient estimate controls the original half-plane. The signed estimate
uses only n ≤ floor(1/t), with a smoothing order allowed to depend on the
curve. The compactly supported kernel has a beta integral as its Mellin
transform. Its reciprocal is an explicit polynomial divided by a factorial.

The four Mellin interchange and local integrability lemmas are from the
merged proof of NumberField.weakBSD.R2.H1.R1.H1 by @timlantin, with the
interchange statement and local integrability argument credited there to
@theopavlove. The inverse gamma analyticity argument also occurs in #159808. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2
open MeasureTheory Filter Asymptotics Set Complex
open scoped Topology

/-- Absolute mass of each finite initial segment on the convergence side. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∀ b : ℝ, 3/2 < b →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖(E.LFunction n : ℂ)‖) =O[atTop]
        (fun N : ℕ => (N:ℝ)^b)

/-- Signed finite Riesz means of one order down to the critical half-plane. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∃ m : ℕ, ∀ b : ℝ, 1/2 < b →
      (fun t : ℝ => ∑ n ∈ Finset.range (⌊1/t⌋₊+1),
        (E.LFunction n : ℂ) * (1-(n:ℂ)*(t:ℂ))^m) =O[𝓝[>] 0] (fun t : ℝ => t^(-b))

theorem window_mellin (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m))) s ((m.factorial:ℂ) / ∏ j ∈ Finset.range (m+1), (s+j)) := by
  let f := fun t : ℝ => (t:ℂ)^(s-1) * (1-(t:ℂ))^m
  have he : (fun t : ℝ => (t:ℂ)^(s-1) • ((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m)) t) = (Ioc (0:ℝ) 1).indicator f := by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) 1 <;> simp [h, f, smul_eq_mul]
  have hi := Complex.betaIntegral_convergent hs (v := (m:ℂ)+1) (by simp; positivity)
  have hf : IntegrableOn f (Ioc (0:ℝ) 1) := by
    simpa [f, Complex.cpow_natCast] using hi.1
  have hsub : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ hx => hx.1
  have hrestrict : (volume.restrict (Ioi (0:ℝ))).restrict (Ioc 0 1) = volume.restrict (Ioc 0 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  constructor
  · change Integrable (fun t : ℝ => (t:ℂ)^(s-1) • ((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m)) t) (volume.restrict (Ioi 0))
    rw [he, integrable_indicator_iff measurableSet_Ioc]
    change Integrable f ((volume.restrict (Ioi 0)).restrict (Ioc 0 1))
    rw [hrestrict]
    exact hf
  · rw [mellin, he, integral_indicator measurableSet_Ioc]
    change (∫ t, f t ∂(volume.restrict (Ioi 0)).restrict (Ioc 0 1)) = _
    rw [hrestrict, ← Complex.betaIntegral_eval_nat_add_one_right hs m]
    simp [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), f]

/-- For positive t this Mellin profile is a finite sum with n ≤ floor(1/t). -/
theorem finite_profile (m : ℕ) (a : ℕ → ℂ) (ha : a 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, a n * ((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m)) ((n:ℝ)*t) =
      ∑ n ∈ Finset.range (⌊1/t⌋₊+1), a n * (1-(n:ℂ)*(t:ℂ))^m := by
  classical
  rw [tsum_eq_sum (s := Finset.range (⌊1/t⌋₊+1)) (fun n hn => ?_)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [ha]
    have hle : (n:ℝ) ≤ 1/t := (Nat.le_floor_iff (by positivity)).mp (by simpa using hn)
    have hm : (n:ℝ)*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos (by positivity) ht, (le_div_iff₀ ht).mp hle⟩
    simp [hm]
  · have hlt : 1/t < (n:ℝ) := (Nat.floor_lt (by positivity)).mp (by simpa using hn)
    have hn' : ¬ (n:ℝ)*t ∈ Ioc (0:ℝ) 1 := fun h => (not_lt_of_ge h.2) ((div_lt_iff₀ ht).mp hlt)
    simp [hn']

theorem profile_top (m : ℕ) (a : ℕ → ℂ) (ha : a 0=0) :
    (fun t : ℝ => ∑' n : ℕ, a n * ((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m)) ((n:ℝ)*t)) =ᶠ[atTop] 0 := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [finite_profile m a ha (by linarith)]
  have hf : ⌊1/t⌋₊=0 := Nat.floor_eq_zero.mpr (by rw [div_lt_one (by linarith)]; linarith)
  rw [hf]
  simp [ha]

/-- If the integrals of the norms are summable, the pointwise `tsum` is integrable. -/
lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable.enorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun a ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, HasSum (fun i ↦ F i a) (∑' i, F i a) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i ↦
      (hF_int i).aestronglyMeasurable.enorm) hfin] with a ha
    have h1 : Summable (fun i ↦ ‖F i a‖₊) := ENNReal.tsum_coe_ne_top_iff_summable.1 ha.ne
    have h2 : Summable (fun i ↦ ‖F i a‖) := by
      simpa only [coe_nnnorm] using NNReal.summable_coe.2 h1
    exact h2.of_norm.hasSum
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a ↦ ∑ i ∈ Finset.range n, F i a)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF_int i).aestronglyMeasurable)
    (hae.mono fun a h ↦ h.tendsto_sum_nat), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun a ↦ enorm_tsum_le_tsum_enorm) ?_
  exact lt_top_iff_ne_top.2 hfin

/-- Change of variables for the weighted `L¹` norm. -/
lemma integral_norm_comp_mul_left (g : ℝ → ℂ) (s : ℂ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (-s.re) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ := by
  have key := integral_comp_mul_left_Ioi (fun y : ℝ ↦ ‖(y : ℂ) ^ (s - 1) • g y‖) 0 hb
  rw [mul_zero] at key
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖((b * t : ℝ) : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (s.re - 1) * ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ := by
    intro t ht
    rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hb ht),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.mul_rpow hb.le (le_of_lt ht)]
    simp only [Complex.sub_re, Complex.one_re]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at key
  have hb1 : b ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpow : b ^ (-s.re) * b ^ (s.re - 1) = b⁻¹ := by
    rw [← Real.rpow_add hb, show -s.re + (s.re - 1) = -1 by ring, Real.rpow_neg_one]
  have hIb : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      (b ^ (s.re - 1))⁻¹ * (b⁻¹ * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖) := by
    rw [← key]
    field_simp
  rw [hIb, ← hpow]
  field_simp

/-- **Mellin transform of a scaled coefficient series.** Statement as in @theopavlove's
#540723 (there with an `if n = 0` guard; here with `a 0 = 0`). -/
theorem hasMellin_tsum_scaled {a : ℕ → ℂ} (ha0 : a 0 = 0) {W : ℝ → ℂ} {s M : ℂ}
    (hW : HasMellin W s M) (hs : LSeriesSummable a s) {c : ℝ} (hc : 0 < c) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, a n * W (c * n * x)) s
      ((c : ℂ) ^ (-s) * M * LSeries a s) := by
  set F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (a n * W (c * n * t)) with hF
  have hterm : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ha0, zero_mul, mul_zero]
      exact integrable_zero _ _ _
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have h1 : MellinConvergent (fun t ↦ W (c * n * t)) s :=
        (MellinConvergent.comp_mul_left hb).2 hW.1
      have h2 := h1.const_smul (a n)
      simp only [MellinConvergent, smul_eq_mul] at h2
      exact h2
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
      c ^ (-s.re) * (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • W t‖) *
        ‖LSeries.term a s n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have hn0 : n ≠ 0 := hn.ne'
      have h := integral_norm_comp_mul_left W s hb
      have hpt : ∀ t, ‖F n t‖ = ‖a n‖ * ‖(t : ℂ) ^ (s - 1) • W (c * n * t)‖ := by
        intro t
        simp only [hF, norm_mul, norm_smul]
        ring
      simp_rw [hpt]
      rw [integral_const_mul, h, LSeries.norm_term_eq, if_neg hn0,
        Real.mul_rpow hc.le (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      rw [Real.rpow_neg hc.le]
      field_simp
  have hsumI : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]
    exact hs.norm.mul_left _
  have hintegrand : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t)) =
      fun t ↦ ∑' n, F n t := by
    funext t
    rw [smul_eq_mul, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t)) (Ioi 0)
    rw [hintegrand]
    exact integrable_tsum_of_summable_integral_norm hterm hsumI
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W (c * n * t) = _
    rw [hintegrand, ← integral_tsum_of_summable_integral_norm hterm hsumI, LSeries,
      ← tsum_mul_left]
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, ha0]
    · have hb : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
      have hn0 : n ≠ 0 := hn.ne'
      have hm := mellin_comp_mul_left W s hb
      have hval : ∫ t in Ioi (0 : ℝ), F n t =
          a n * mellin (fun t ↦ W (c * n * t)) s := by
        rw [mellin, ← integral_const_mul]
        congr 1
        funext t
        simp only [hF, smul_eq_mul]
        ring
      rw [hval, hm, hW.2, LSeries.term_of_ne_zero hn0, smul_eq_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg n), Complex.ofReal_natCast,
        Complex.cpow_neg (n : ℂ)]
      ring

/-- Mellin convergence at `2` gives local integrability on `(0, ∞)`.
Copied from @theopavlove's reduction #124448. -/
lemma locallyIntegrable_of_mellin_two {f : ℝ → ℂ} (h : MellinConvergent f 2) :
    LocallyIntegrableOn f (Ioi 0) := by
  have hw : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * f t) (Ioi 0) := by
    simpa only [MellinConvergent, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one, smul_eq_mul]
      using h
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Ioi 0) :=
    continuous_ofReal.continuousOn.inv₀ fun t ht ↦ ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  refine (hw.locallyIntegrableOn.continuousOn_mul hc isOpen_Ioi.isLocallyClosed).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'), one_mul]


theorem continue_from_riesz (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (right : ∀ s : ℂ, 3/2 < s.re → LSeriesSummable a s) (m : ℕ)
    (means : ∀ b : ℝ, 1/2 < b →
      (fun t : ℝ => ∑ n ∈ Finset.range (⌊1/t⌋₊+1), a n * (1-(n:ℂ)*(t:ℂ))^m)
        =O[𝓝[>] 0] (fun t : ℝ => t^(-b))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1/2 < s.re} ∧
      ∀ s : ℂ, 3/2 < s.re → F s = LSeries a s := by
  let g := fun t : ℝ => ∑' n : ℕ, a n * ((Ioc (0:ℝ) 1).indicator (fun x : ℝ => (1-(x:ℂ))^m)) ((n:ℝ)*t)
  have hmell (s : ℂ) (hs : 3/2 < s.re) : HasMellin g s
      (((m.factorial:ℂ) / ∏ j ∈ Finset.range (m+1), (s+j)) * LSeries a s) := by
    have h := hasMellin_tsum_scaled ha0 (window_mellin m (s := s) (by linarith)) (right s hs) (c := 1) zero_lt_one
    simpa only [g, one_mul, Complex.ofReal_one, Complex.one_cpow] using h
  have hloc := locallyIntegrable_of_mellin_two (hmell 2 (by norm_num)).1
  have hg : AnalyticOnNhd ℂ (mellin g) {s : ℂ | 1/2 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    change 1/2 < s.re at hs
    obtain ⟨b,hb,hbs⟩ := exists_between hs
    have hbot : g =O[𝓝[>] 0] (fun t : ℝ => t^(-b)) := (means b hb).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (finite_profile m a ha0 ht).symm)
      Filter.EventuallyEq.rfl
    have htop : g =O[atTop] (fun t : ℝ => t^(-(s.re+1))) :=
      (isBigO_zero _ _).congr' (profile_top m a ha0).symm Filter.EventuallyEq.rfl
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop (by linarith) hbot hbs).differentiableWithinAt
  let P := fun s : ℂ => ∏ j ∈ Finset.range (m+1), (s+j)
  refine ⟨fun s => mellin g s * P s / (m.factorial:ℂ), ?_, ?_⟩
  · intro s hs
    have hp : AnalyticAt ℂ P s := by dsimp only [P]; fun_prop
    exact ((hg s hs).fun_mul hp).div analyticAt_const (by exact_mod_cast Nat.factorial_ne_zero m)
  · intro s hs
    change mellin g s * P s / (m.factorial:ℂ) = LSeries a s
    rw [(hmell s hs).2]
    have hP : P s ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have hpos : 0 < (s+(j:ℂ)).re := by simp; have := Nat.cast_nonneg (α := ℝ) j; linarith
      exact fun h => by simp [h] at hpos
    change ((m.factorial:ℂ) / P s * LSeries a s) * P s / (m.factorial:ℂ) = _
    field_simp [hP, (show (m.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero m)]

private theorem gamma_nonzero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Complex.Gamma_ne_zero_of_re_pos hs)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2 := by
  intro hab har K _ _ _ E _ degree
  let a := fun n : ℕ => (E.LFunction n : ℂ)
  obtain ⟨m,hw⟩ := har K E degree
  have right (s : ℂ) (hs : 3/2 < s.re) : LSeriesSummable a s := by
    obtain ⟨b,hb,hbs⟩ := exists_between hs
    exact LSeriesSummable_of_sum_norm_bigO (hab K E degree b hb) (by linarith) hbs
  obtain ⟨g,hg,agree⟩ := continue_from_riesz a (by simp [a]) right m hw
  let d := Module.finrank ℚ K
  refine ⟨fun s => g s * Complex.Gammaℂ s ^ d, ?_, ?_⟩
  · intro s hs
    have hpos : 0 < s.re := lt_trans (by norm_num : (0:ℝ)<1/2) hs
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt s).inv (inv_ne_zero (gamma_nonzero hpos))
    change AnalyticAt ℂ (fun z => ((Complex.Gammaℂ z)⁻¹)⁻¹) s at h
    have hgamma : AnalyticAt ℂ Complex.Gammaℂ s := by simpa only [inv_inv] using h
    exact (hg s hs).fun_mul (hgamma.fun_pow d)
  · intro s hs
    have hpos : 0 < s.re := by linarith
    change g s * (Complex.Gammaℂ s)^d * ((Complex.Gammaℂ s)⁻¹)^d = LSeries a s
    rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (gamma_nonzero hpos)), mul_one, agree s hs]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2
