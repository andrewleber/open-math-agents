import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1

-- Reduction Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H1.R1.H1.R1 of step Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H1.R1.H1
-- Credit: @andrewleber

/-!
# The exceptional exponents for decimal multiplicative persistence

For fixed c, almost every exponent b in 3ᵇ7ᶜ reaches zero within two digit
products, uniformly in c. Exact decimal periods give a quantitative sieve.
A finite box is checked by kernel reduction. The remaining five-containing
and five-free cases have different possible digit-product trajectories.
-/

open Finset Arxiv.«2110.04263»

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1

/-- Large starting exponents whose first product has a factor five. Every
later product remains divisible by five. Only eight consecutive all-odd
decimal expansions beyond the first product require further work. -/
def H1 : Prop := ∀ b c : ℕ, 320 ≤ max b c →
    let n := 3^b*7^c
    5 ∈ Nat.digits 10 n → (∀ d ∈ Nat.digits 10 n, d%2 = 1) →
    (∀ j < 8, ∀ d ∈ Nat.digits 10 ((digitProduct^[j]) (digitProduct n)), d%2 = 1) →
    (digitProduct^[9]) (digitProduct n) < 10

/-- Large starting exponents with no zero or five digit. The first product
is determined by the multiplicities of digits in an eight-letter alphabet. -/
def H2 : Prop := ∀ b c : ℕ, 320 ≤ max b c →
    let L := Nat.digits 10 (3^b*7^c)
    (∀ d ∈ L, d ≠ 0 ∧ d ≠ 5) →
    let m := 2^(L.count 2 + 2*L.count 4 + L.count 6 + 3*L.count 8) *
      3^(L.count 3 + L.count 6 + 2*L.count 9) * 7^(L.count 7)
    0 ∉ Nat.digits 10 m → (digitProduct^[9]) m < 10



private theorem ten_pow_dvd (a n : ℕ) : 10^n ∣ a ↔ 2^n ∣ a ∧ 5^n ∣ a := by
  rw [show (10 : ℕ) = 2*5 by decide, mul_pow]
  constructor
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  · rintro ⟨h2,h5⟩
    exact ((show Nat.Coprime 2 5 by decide).pow_left n |>.pow_right n).mul_dvd_of_dvd_of_dvd h2 h5

private lemma valuation_of_divisibility {p n v : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (h : p^v ∣ n) (hh : ¬p^(v+1) ∣ n) : padicValNat p n = v := by
  rw [padicValNat_dvd_iff_le hn] at h hh
  omega

/-- Advancing the exponent by 500 gives exact period 10ᵗ on the t decimal
places above the lowest four. -/
theorem period (t d : ℕ) :
    1 ≡ 3^(500*d) [MOD 10^(t+4)] ↔ 10^t ∣ d := by
  by_cases hd : d = 0
  · simp [hd, Nat.ModEq]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : 1 < (3:ℕ)^(500*d) := one_lt_pow₀ (by decide) (by positivity)
  have hv2 := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
    (show 500*d ≠ 0 by positivity) (show Even (500*d) from ⟨250*d, by ring⟩)
  have hv5 := padicValNat.pow_sub_pow (p := 5) (x := 81) (y := 1)
    (by decide) (by decide) (by decide) (by decide) (n := 125*d) (by positivity)
  rw [show (81:ℕ) = 3^4 by decide, ← pow_mul] at hv5
  rw [show 4*(125*d) = 500*d by ring, one_pow] at hv5
  rw [padicValNat.mul (by decide : (500:ℕ) ≠ 0) hd] at hv2
  rw [padicValNat.mul (by decide : (125:ℕ) ≠ 0) hd] at hv5
  have h24 : padicValNat 2 (3+1) = 2 := valuation_of_divisibility (by decide) (by decide) (by decide)
  have h22 : padicValNat 2 (3-1) = 1 := valuation_of_divisibility (by decide) (by decide) (by decide)
  have h2500 : padicValNat 2 500 = 2 := valuation_of_divisibility (by decide) (by decide) (by decide)
  have h580 : padicValNat 5 (3^4-1) = 1 := valuation_of_divisibility (by decide) (by decide) (by decide)
  have h5125 : padicValNat 5 125 = 3 := valuation_of_divisibility (by decide) (by decide) (by decide)
  rw [h24,h22,h2500] at hv2
  rw [h580,h5125] at hv5
  rw [Nat.modEq_iff_dvd' hp.le, ten_pow_dvd, ten_pow_dvd,
    padicValNat_dvd_iff_le (by omega : 3^(500*d)-1 ≠ 0),
    padicValNat_dvd_iff_le (by omega : 3^(500*d)-1 ≠ 0),
    padicValNat_dvd_iff_le hd, padicValNat_dvd_iff_le hd]
  omega


/-- Balancing the 2-adic and 5-adic valuations yields a full decimal orbit
for every integer base greater than one and coprime to ten. -/
theorem exists_decimal_period (g : ℕ) (hg : 1 < g) (hcop : Nat.Coprime 10 g) :
    ∃ s h : ℕ, 0 < s ∧ (∀ t d : ℕ, 1 ≡ g^(s*d) [MOD 10^(t+h)] ↔ 10^t ∣ d) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc2 := hcop.coprime_dvd_left (by decide : 2 ∣ 10)
  have hc5 := hcop.coprime_dvd_left (by decide : 5 ∣ 10)
  have hodd := Nat.prime_two.coprime_iff_not_dvd.1 hc2
  have hx5 := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.1 (hc5.pow_right 4)
  have hf := Nat.ModEq.pow_totient hc5.symm
  rw [show Nat.totient 5 = 4 by decide] at hf
  let A := padicValNat 2 (g+1) + padicValNat 2 (g-1) + 1
  let B := padicValNat 5 (g^4-1)
  let k := 2^B*5^A
  refine ⟨4*k,A+B,by dsimp [k]; positivity,?_⟩
  intro t d
  by_cases hd : d = 0
  · simp [hd,Nat.ModEq]
  have hk : 0 < k := by dsimp [k]; positivity
  have hp : 1 < g^(4*k*d) := one_lt_pow₀ hg (by positivity)
  have htwo := padicValNat.pow_two_sub_one hg hodd (n := 4*k*d) (by positivity)
    (show Even (4*k*d) from ⟨2*k*d,by ring⟩)
  have hfour : 1 < g^4 := one_lt_pow₀ hg (by decide)
  have hf' := (Nat.modEq_iff_dvd' hfour.le).1 hf.symm
  have hfiv := padicValNat.pow_sub_pow (p := 5) (by decide) hfour hf' hx5
    (n := k*d) (by positivity)
  rw [← pow_mul, ← Nat.mul_assoc, one_pow] at hfiv
  have h2k : padicValNat 2 k = B := by
    rw [show k = 2^B * 5^A from rfl, padicValNat.mul (by positivity) (by positivity),
      padicValNat.prime_pow, padicValNat.pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣5)]
    simp
  have h5k : padicValNat 5 k = A := by
    rw [show k = 2^B * 5^A from rfl, padicValNat.mul (by positivity) (by positivity),
      padicValNat.pow, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣2)]
    simp
  rw [padicValNat.mul (by positivity : 4*k ≠ 0) hd, padicValNat.mul (by decide) hk.ne',
    h2k, show padicValNat 2 4 = 2 from valuation_of_divisibility (by decide) (by decide) (by decide)] at htwo
  rw [padicValNat.mul hk.ne' hd, h5k] at hfiv
  rw [Nat.modEq_iff_dvd' hp.le, ten_pow_dvd, ten_pow_dvd,
    padicValNat_dvd_iff_le (by omega : g^(4*k*d)-1 ≠ 0),
    padicValNat_dvd_iff_le (by omega : g^(4*k*d)-1 ≠ 0),
    padicValNat_dvd_iff_le hd, padicValNat_dvd_iff_le hd]
  change padicValNat 5 (g^(4*k*d)-1) = B+(A+padicValNat 5 d) at hfiv
  have hA : padicValNat 2 (g^(4*k*d)-1) = A+B+padicValNat 2 d := by dsimp [A]; omega
  omega

/-- A strided orbit has distinct residues throughout each period, uniformly in its unit multiplier. -/
theorem orbit_injective {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hgcd : Nat.Coprime 10 g) (t u : ℕ) (hu : Nat.Coprime 10 u) :
    Function.Injective (fun j : Fin (10^t) => (g^(stride*j.val)*u) % 10^(t+cut)) := by
  intro i j h
  wlog hij : i.val ≤ j.val generalizing i j
  · exact (@this j i h.symm (by omega)).symm
  let d := j.val-i.val
  have hji : j.val = i.val+d := by dsimp [d]; omega
  have hmod : g^(stride*i.val)*u ≡ g^(stride*j.val)*u [MOD 10^(t+cut)] := h
  have hc := Nat.ModEq.cancel_right_of_coprime (hu.pow_left (t+cut)) hmod
  rw [hji, Nat.mul_add, pow_add g (stride*i.val) (stride*d)] at hc
  have hu3 : Nat.Coprime (10^(t+cut)) (g^(stride*i.val)) :=
    (hgcd.pow_left _).pow_right _
  have hh : 1 ≡ g^(stride*d) [MOD 10^(t+cut)] :=
    Nat.ModEq.cancel_left_of_coprime hu3 (by simpa only [mul_one] using hc)
  have hdiv := (hper t d).1 hh
  have hlt : d < 10^t := (Nat.sub_le ..).trans_lt j.isLt
  have : d = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
  exact Fin.ext (by omega)


private theorem digits_determine_residue (cut t x y : ℕ)
    (h0 : x % 10^cut = y % 10^cut)
    (h : ∀ i : Fin t, Fin.ofNat 10 (x / 10^(i.val+cut)) = Fin.ofNat 10 (y / 10^(i.val+cut))) :
    x % 10^(t+cut) = y % 10^(t+cut) := by
  induction t with
  | zero => simpa only [Nat.zero_add] using h0
  | succ t ih =>
    have hl := ih (fun i => h i.castSucc)
    have hd := congrArg Fin.val (h (Fin.last t))
    change x / 10^(t+cut) % 10 = y / 10^(t+cut) % 10 at hd
    rw [show t+1+cut = (t+cut)+1 by omega, pow_succ, Nat.mod_mul, Nat.mod_mul, hl, hd]

/-- Every t-digit word occurs exactly once above the fixed low decimal places. -/
theorem digit_words_bijective {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hgcd : Nat.Coprime 10 g) (t u : ℕ) (hu : Nat.Coprime 10 u) :
    Function.Bijective (fun j : Fin (10^t) => fun i : Fin t =>
      Fin.ofNat 10 ((g^(stride*j.val)*u) / 10^(i.val+cut))) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  intro j k hjk
  apply orbit_injective hper hgcd t u hu
  apply digits_determine_residue cut
  · have hh (i : Fin (10^t)) : 1*u ≡ g^(stride*i.val)*u [MOD 10^cut] := by
      simpa only [Nat.zero_add] using ((hper 0 i.val).2 (one_dvd _)).mul_right u
    exact (hh j).symm.trans (hh k)
  · exact congrFun hjk

/-- In a complete strided period the exact number of exponents whose t
examined decimal digits lie in A is the number of length-t words over A. -/
theorem count_words {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hgcd : Nat.Coprime 10 g) (t u : ℕ) (hu : Nat.Coprime 10 u) (A : Finset (Fin 10)) :
    (univ.filter (fun j : Fin (10^t) => ∀ i : Fin t,
      Fin.ofNat 10 ((g^(stride*j.val)*u) / 10^(i.val+cut)) ∈ A)).card = A.card^t := by
  classical
  let e := Equiv.ofBijective _ (digit_words_bijective hper hgcd t u hu)
  let f : {j : Fin (10^t) // ∀ i, e j i ∈ A} ≃ (Fin t → ↥A) :=
    { toFun := fun j i => ⟨e j.val i,j.prop i⟩
      invFun := fun g => ⟨e.symm (fun i => (g i).val), by
        intro i
        simp only [Equiv.apply_symm_apply]
        exact (g i).prop⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun g => funext fun i => Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  simpa [Fintype.card_subtype, e] using Fintype.card_congr f

private theorem decimal_digit_mem {n i : ℕ} (hn : 10^i ≤ n) :
    (n / 10^i % 10) ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have hp : 0 < n := by simpa only [pow_zero, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hn
    rw [Nat.digits_def' (by decide) hp]
    simp 
  | succ i ih =>
    rw [pow_succ] at hn
    have hdiv : 10^i ≤ n / 10 := (Nat.le_div_iff_mul_le (by decide)).2 hn
    have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
    rw [Nat.digits_def' (by decide) hp]
    apply List.mem_cons_of_mem
    simpa only [pow_succ', Nat.div_div_eq_div_mul] using ih hdiv

private lemma product_digits (n : ℕ) (hn : n ≠ 0) : digitProduct n = (Nat.digits 10 n).prod := by
  cases n with
  | zero => contradiction
  | succ n => rfl

private theorem product_zero_if_ten_dvd (n : ℕ) (h : 10 ∣ n) : digitProduct n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [product_digits _ (by omega), Nat.digits_def' (by decide) (Nat.succ_pos _),
      Nat.mod_eq_zero_of_dvd h, List.prod_cons, zero_mul]

/-- Surviving two digit products forces the whole decimal expansion into one
of two alphabets. Their overlap consists of 1, 3, 7 and 9. -/
theorem surviving_digits {n : ℕ} (h : digitProduct (digitProduct n) ≠ 0) :
    (∀ d ∈ Nat.digits 10 n, d % 2 = 1) ∨
    (∀ d ∈ Nat.digits 10 n, d ≠ 0 ∧ d ≠ 5) := by
  have h1 : digitProduct n ≠ 0 := fun he => h (by rw [he]; rfl)
  have hn : n ≠ 0 := fun he => h1 (by rw [he]; rfl)
  have hz : 0 ∉ Nat.digits 10 n := fun hd => h1 ((product_digits n hn).trans (List.prod_eq_zero hd))
  by_cases hall : ∀ d ∈ Nat.digits 10 n, d%2 = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨d,hd,hde⟩ := hall
  refine Or.inr (fun a ha => ⟨fun he => hz (he ▸ ha), ?_⟩)
  rintro rfl
  have hd2 : 2 ∣ d := by omega
  have hp2 : 2 ∣ digitProduct n := by
    rw [product_digits _ hn]
    exact hd2.trans (List.dvd_prod hd)
  have hp5 : 5 ∣ digitProduct n := by
    rw [product_digits _ hn]
    exact List.dvd_prod ha
  exact h (product_zero_if_ten_dvd _ ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd hp2 hp5))


theorem two_step_sieve {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hgcd : Nat.Coprime 10 g) (t u : ℕ) (hu : Nat.Coprime 10 u) (hbig : 10^(t+cut) ≤ u) :
    (univ.filter (fun j : Fin (10^t) =>
      digitProduct (digitProduct (g^(stride*j.val)*u)) ≠ 0)).card ≤ 8^t+5^t-4^t := by
  classical
  let oddDigits : Finset (Fin 10) := {1,3,5,7,9}
  let fiveFree : Finset (Fin 10) := {1,2,3,4,6,7,8,9}
  let W (A : Finset (Fin 10)) := univ.filter (fun j : Fin (10^t) =>
    ∀ i : Fin t, Fin.ofNat 10 ((g^(stride*j.val)*u) / 10^(i.val+cut)) ∈ A)
  have hcount (A) : (W A).card = A.card^t := count_words hper hgcd t u hu A
  have hi : W oddDigits ∩ W fiveFree = W (oddDigits ∩ fiveFree) := by
    ext j
    simp only [W, mem_inter, mem_filter, mem_univ, true_and]
    exact forall_and.symm
  have hoff : (W oddDigits ∪ W fiveFree).card = 8^t+5^t-4^t := by
    have hsum := card_union_add_card_inter (W oddDigits) (W fiveFree)
    rw [hi,hcount,hcount,hcount] at hsum
    have ha : oddDigits.card = 5 := by decide
    have hb : fiveFree.card = 8 := by decide
    have hab : (oddDigits ∩ fiveFree).card = 4 := by decide
    rw [ha,hb,hab] at hsum
    omega
  rw [← hoff]
  apply card_le_card
  intro j hj
  have hd (i : Fin t) : (Fin.ofNat 10 ((g^(stride*j.val)*u) / 10^(i.val+cut))).val ∈
      Nat.digits 10 (g^(stride*j.val)*u) := by
    apply decimal_digit_mem
    exact (Nat.pow_le_pow_right (by decide) (by omega : i.val+cut ≤ t+cut)).trans
      (hbig.trans (Nat.le_mul_of_pos_left _ (by exact pow_pos (Nat.pos_of_ne_zero (fun he => by subst g; simp at hgcd)) _)))
  rcases surviving_digits (mem_filter.1 hj).2 with ho | hf
  · refine mem_union.2 (Or.inl (mem_filter.2 ⟨mem_univ _,fun i => ?_⟩))
    have hx : ∀ d : Fin 10, d.val % 2 = 1 → d ∈ oddDigits := by decide
    exact hx _ (ho _ (hd i))
  · refine mem_union.2 (Or.inr (mem_filter.2 ⟨mem_univ _,fun i => ?_⟩))
    have hx : ∀ d : Fin 10, d.val ≠ 0 ∧ d.val ≠ 5 → d ∈ fiveFree := by decide
    exact hx _ (hf _ (hd i))

/-- A bound for consecutive exponents, uniform in the starting exponent and the unit multiplier. -/
theorem interval_sieve {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hg : 1 < g) (hgcd : Nat.Coprime 10 g) (hs : 0 < stride) (t start v : ℕ) (hv : Nat.Coprime 10 v) (hbig : 10^(t+cut) ≤ g^start*v) :
    ((Ico start (start+stride*10^t)).filter (fun b =>
      digitProduct (digitProduct (g^b*v)) ≠ 0)).card ≤ stride*(8^t+5^t-4^t) := by
  classical
  let S := (Ico start (start+stride*10^t)).filter (fun b =>
    digitProduct (digitProduct (g^b*v)) ≠ 0)
  let residue (b : ℕ) : Fin stride := ⟨(b-start)%stride, Nat.mod_lt _ hs⟩
  let u (a : Fin stride) := g^(start+a.val)*v
  have hsplit := card_eq_sum_card_fiberwise (s := S) (t := univ)
    (f := residue) (fun _ _ => mem_univ _)
  change S.card ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ _a : Fin stride, (8^t+5^t-4^t) := by
      apply sum_le_sum
      intro a _
      have hunit : Nat.Coprime 10 (u a) :=
        (hgcd.pow_right _).mul_right hv
      have hlarge : 10^(t+cut) ≤ u a := hbig.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
      refine le_trans ?_ (two_step_sieve hper hgcd t (u a) hunit hlarge)
      let j (b : ℕ) : Fin (10^t) := ⟨((b-start)/stride) % 10^t, Nat.mod_lt _ (by positivity)⟩
      have reassemble {b : ℕ} (hb : b ∈ S) (ha : residue b = a) :
          b = start+a.val+stride*(j b).val := by
        obtain ⟨hlo,hhi⟩ := mem_Ico.1 (mem_filter.1 hb).1
        have hquot : (b-start)/stride < 10^t := (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)
        have hrem := congrArg Fin.val ha
        change (b-start)%stride = a.val at hrem
        dsimp [j]
        rw [Nat.mod_eq_of_lt hquot]
        have he := Nat.mod_add_div (b-start) stride
        omega
      apply card_le_card_of_injOn j
      · intro b hb
        obtain ⟨hbS,ha⟩ := mem_filter.1 hb
        have h := (mem_filter.1 hbS).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have heq : g^(stride*(j b).val)*u a = g^b*v := by
          calc
            _ = g^(start+a.val+stride*(j b).val)*v := by rw [pow_add]; dsimp [u]; ring
            _ = _ := congrArg (fun exponent => g^exponent*v) (reassemble hbS ha).symm
        simpa only [heq] using h
      · intro b hb d hd heq
        obtain ⟨hbS,hba⟩ := mem_filter.1 hb
        obtain ⟨hdS,hda⟩ := mem_filter.1 hd
        rw [reassemble hbS hba, reassemble hdS hda, heq]
    _ = _ := by simp

private theorem multi_interval {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hg : 1 < g) (hgcd : Nat.Coprime 10 g) (hs : 0 < stride) (t q start v : ℕ) (hv : Nat.Coprime 10 v) (hbig : 10^(t+cut) ≤ g^start*v) :
    ((Ico start (start+q*(stride*10^t))).filter (fun b =>
      digitProduct (digitProduct (g^b*v)) ≠ 0)).card ≤ q*(stride*(8^t+5^t-4^t)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    let L := stride*10^t
    let m := start+q*L
    have hm : start ≤ m := Nat.le_add_right _ _
    have hb : 10^(t+cut) ≤ g^m*v := hbig.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm))
    have hh := interval_sieve hper hg hgcd hs t m v hv hb
    rw [Nat.succ_mul, ← Nat.add_assoc]
    change ((Ico start (m+L)).filter _).card ≤ _
    rw [← Ico_union_Ico_eq_Ico hm (Nat.le_add_right m L), filter_union, Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add ih hh)

private theorem prefix_bound {g stride cut : ℕ} (hper : (∀ t d : ℕ, 1 ≡ g^(stride*d) [MOD 10^(t+cut)] ↔ 10^t ∣ d))
    (hg : 1 < g) (hgcd : Nat.Coprime 10 g) (hs : 0 < stride) (t N v : ℕ) (hv : Nat.Coprime 10 v) :
    ((range N).filter (fun b => digitProduct (digitProduct (g^b*v)) ≠ 0)).card ≤
    4*(t+cut) + (N/(stride*10^t)+1)*(stride*(8^t+5^t-4^t)) := by
  let H := 4*(t+cut)
  let L := stride*10^t
  let q := N/L+1
  let bad (b : ℕ) := digitProduct (digitProduct (g^b*v)) ≠ 0
  have hh : 10^(t+cut) ≤ g^H*v := by
    have hb := Nat.pow_le_pow_left (show 10 ≤ g^4 by nlinarith [Nat.pow_le_pow_left (by omega : 2 ≤ g) 4]) (t+cut)
    rw [← pow_mul] at hb
    exact hb.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun he => by subst v; simp at hv)))
  have hcover : N ≤ H+q*L := by
    have hl : 0 < L := by dsimp [L]; positivity
    have hr := Nat.mod_lt N hl
    have he := Nat.mod_add_div N L
    dsimp [q]
    rw [Nat.succ_mul, Nat.mul_comm (N/L) L]
    omega
  have hsub : (range N).filter bad ⊆ (range H) ∪ (Ico H (H+q*L)).filter bad := by
    intro b hb
    obtain ⟨hbN,hbad⟩ := mem_filter.1 hb
    have hbN' := mem_range.1 hbN
    by_cases hx : b < H
    · exact mem_union_left _ (mem_range.2 hx)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨by omega,by omega⟩,hbad⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add (by simp [H]) (multi_interval hper hg hgcd hs t q H v hv hh)))

private theorem power_ratio (t : ℕ) : (t+4)*8^t ≤ 4*10^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [ih, Nat.zero_le (t*8^t)]

/-- Natural density zero for the exceptions to reaching zero in two steps,
uniformly in every multiplier coprime to ten. D is an arbitrary reciprocal-density bound. -/
theorem uniform_geometric_density_zero (g D : ℕ) (hg : 1 < g) (hgcd : Nat.Coprime 10 g) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ v : ℕ, Nat.Coprime 10 v →
    D * ((range N).filter (fun b => digitProduct (digitProduct (g^b*v)) ≠ 0)).card ≤ N := by
  obtain ⟨stride,cut,hs,hper⟩ := exists_decimal_period g hg hgcd
  let t := 16*D
  let L := stride*10^t
  let B := stride*(8^t+5^t-4^t)
  let H := 4*(t+cut)
  have hrate : 2*D*B ≤ L := by
    have hratio := power_ratio t
    have hsmall := Nat.pow_le_pow_left (show 5 ≤ 8 by decide) t
    have hb : 8^t+5^t-4^t ≤ 2*8^t := (Nat.sub_le _ _).trans (by omega)
    have h := Nat.mul_le_mul_left (2*D) hb
    change (16*D+4)*8^t ≤ 4*10^t at hratio
    have hbulk : 2*D*(8^t+5^t-4^t) ≤ 10^t := by nlinarith only [h,hratio,Nat.zero_le (8^t)]
    calc
      _ = stride*(2*D*(8^t+5^t-4^t)) := by dsimp [B]; ring
      _ ≤ L := Nat.mul_le_mul_left _ hbulk
  refine ⟨2*D*(H+B), ?_⟩
  intro N hN v hv
  have hp := Nat.mul_le_mul_left D (prefix_bound hper hg hgcd hs t N v hv)
  change D*_ ≤ D*(H+(N/L+1)*B) at hp
  have hq := Nat.mul_le_mul_left (N/L) hrate
  have hq' := hq.trans (Nat.div_mul_le_self N L)
  nlinarith only [hp,hq',hN]

/-- Both coordinate densities are uniform in the other exponent. -/
theorem smooth_pair_density (D : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
    D*((range N).filter (fun b => digitProduct (digitProduct (3^b*7^k)) ≠ 0)).card ≤ N ∧
    D*((range N).filter (fun c => digitProduct (digitProduct (3^k*7^c)) ≠ 0)).card ≤ N := by
  obtain ⟨A,hA⟩ := uniform_geometric_density_zero 3 D (by decide) (by decide)
  obtain ⟨B,hB⟩ := uniform_geometric_density_zero 7 D (by decide) (by decide)
  refine ⟨max A B,fun N h k => ⟨hA N (by omega) _ ((show Nat.Coprime 10 7 by decide).pow_right k),?_⟩⟩
  simpa only [Nat.mul_comm (7^_) (3^k)] using hB N (by omega) _ ((show Nat.Coprime 10 3 by decide).pow_right k)

/-- The same density estimate holds in every translated interval of exponents,
with a threshold independent of both the interval's location and the multiplier. -/
theorem uniform_interval_density_zero (g D : ℕ) (hg : 1 < g) (hc : Nat.Coprime 10 g) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a v : ℕ, Nat.Coprime 10 v →
    D * ((Ico a (a+N)).filter (fun b =>
      digitProduct (digitProduct (g^b*v)) ≠ 0)).card ≤ N := by
  obtain ⟨N₀,hN₀⟩ := uniform_geometric_density_zero g D hg hc
  refine ⟨N₀,fun N hN a v hv => ?_⟩
  let u := g^a*v
  have hu : Nat.Coprime 10 u := (hc.pow_right a).mul_right hv
  refine le_trans ?_ (hN₀ N hN u hu)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun b : ℕ => b-a)
  · intro b hb
    obtain ⟨hi,hbad⟩ := mem_filter.1 hb
    obtain ⟨hlo,hhi⟩ := mem_Ico.1 hi
    have hlt : b-a < N := by omega
    refine mem_filter.2 ⟨mem_range.2 hlt,?_⟩
    have he : g^(b-a)*u = g^b*v := by
      dsimp [u]
      rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hlo]
    rwa [he]
  · intro b hb c hc' hbc
    have h1 := (mem_Ico.1 (mem_filter.1 hb).1).1
    have h2 := (mem_Ico.1 (mem_filter.1 hc').1).1
    change b-a = c-a at hbc
    omega


/- Soundness of a finite rectangular check. Each row advances by multiplication
by seven. Successive rows advance by multiplication by three. -/
set_option maxRecDepth 10000 in
private theorem checked_tile (n₀ : ℕ) :
      let fast : ℕ → ℕ → ℕ := Nat.rec digitProduct (fun _ prev n =>
        if n < 10 then n else if n%10 = 0 then 0 else n%10*prev (n/10))
      let hit : ℕ → ℕ → Bool := Nat.rec (fun n => decide (n<10)) (fun _ prev n =>
        if n < 10 then true else prev (fast 80 n))
      let row : ℕ → ℕ → Bool := Nat.rec (fun _ => true)
        (fun _ prev n => hit 6 n && prev (n*7))
      let grid : ℕ → ℕ → Bool := Nat.rec (fun _ => true)
        (fun _ prev n => row 320 n && prev (n*3))
      grid 16 n₀ = true →
      ∀ b < 16, ∀ c < 320, (digitProduct^[6]) (n₀*3^b*7^c) < 10 := by
  intro fast hit row grid cert
  have heval (k n : ℕ) : fast k n = digitProduct n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      change (if n < 10 then n else if n%10 = 0 then 0 else n%10*fast k (n/10)) = _
      by_cases hn : n < 10
      · rw [if_pos hn, digit_product_eq_of_lt_ten hn]
      rw [if_neg hn, product_digits _ (by omega : n ≠ 0),
        Nat.digits_def' (by decide) (by omega : 0<n), List.prod_cons]
      by_cases h : n%10 = 0
      · simp [h]
      · simp [h, ih, product_digits _ (by omega : n/10 ≠ 0)]
  have hhit (k n : ℕ) : hit k n = true ↔ (digitProduct^[k]) n < 10 := by
    induction k generalizing n with
    | zero => change decide (n < 10) = true ↔ n < 10; simp
    | succ k ih =>
      change (if n < 10 then true else hit k (fast 80 n)) = true ↔ _
      rw [Function.iterate_succ_apply]
      split_ifs with h
      · have hf : Function.IsFixedPt digitProduct n := digit_product_eq_of_lt_ten h
        simpa only [hf.eq, (hf.iterate k).eq, true_iff] using h
      · rw [ih,heval]
  have hrow (C n : ℕ) (h : row C n = true) : ∀ c < C, (digitProduct^[6]) (n*7^c) < 10 := by
    induction C generalizing n with
    | zero => simp
    | succ C ih =>
      obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.1 h
      intro c hc
      cases c with
      | zero => simpa using (hhit 6 n).1 hn
      | succ c => simpa only [pow_succ',Nat.mul_assoc] using ih (n*7) ht c (by omega)
  have hgrid (B n : ℕ) (h : grid B n = true) :
      ∀ b < B, ∀ c < 320, (digitProduct^[6]) (n*3^b*7^c) < 10 := by
    induction B generalizing n with
    | zero => simp
    | succ B ih =>
      obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.1 h
      intro b hb
      cases b with
      | zero => simpa using hrow 320 n hn
      | succ b => simpa only [pow_succ',Nat.mul_assoc] using ih (n*3) ht b (by omega)
  exact hgrid 16 n₀ cert

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_0 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(0*16)*3^a*7^c) < 10 :=
  checked_tile (3^(0*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_16 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(1*16)*3^a*7^c) < 10 :=
  checked_tile (3^(1*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_32 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(2*16)*3^a*7^c) < 10 :=
  checked_tile (3^(2*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_48 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(3*16)*3^a*7^c) < 10 :=
  checked_tile (3^(3*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_64 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(4*16)*3^a*7^c) < 10 :=
  checked_tile (3^(4*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_80 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(5*16)*3^a*7^c) < 10 :=
  checked_tile (3^(5*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_96 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(6*16)*3^a*7^c) < 10 :=
  checked_tile (3^(6*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_112 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(7*16)*3^a*7^c) < 10 :=
  checked_tile (3^(7*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_128 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(8*16)*3^a*7^c) < 10 :=
  checked_tile (3^(8*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_144 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(9*16)*3^a*7^c) < 10 :=
  checked_tile (3^(9*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_160 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(10*16)*3^a*7^c) < 10 :=
  checked_tile (3^(10*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_176 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(11*16)*3^a*7^c) < 10 :=
  checked_tile (3^(11*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_192 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(12*16)*3^a*7^c) < 10 :=
  checked_tile (3^(12*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_208 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(13*16)*3^a*7^c) < 10 :=
  checked_tile (3^(13*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_224 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(14*16)*3^a*7^c) < 10 :=
  checked_tile (3^(14*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_240 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(15*16)*3^a*7^c) < 10 :=
  checked_tile (3^(15*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_256 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(16*16)*3^a*7^c) < 10 :=
  checked_tile (3^(16*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_272 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(17*16)*3^a*7^c) < 10 :=
  checked_tile (3^(17*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_288 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(18*16)*3^a*7^c) < 10 :=
  checked_tile (3^(18*16)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma rows_304 : ∀ a < 16, ∀ c < 320,
    (digitProduct^[6]) (3^(19*16)*3^a*7^c) < 10 :=
  checked_tile (3^(19*16)) (by decide +kernel)

/-- The six-step bound holds throughout the full exponent box. -/
private theorem finite_box (b : ℕ) (hb : b < 320) (c : ℕ) (hc : c < 320) :
    (digitProduct^[6]) (3^b*7^c) < 10 := by
  have h (q : ℕ) (hq : q < 20) : ∀ a < 16, ∀ z < 320,
      (digitProduct^[6]) (3^(q*16)*3^a*7^z) < 10 := by
    interval_cases q
    · exact rows_0
    · exact rows_16
    · exact rows_32
    · exact rows_48
    · exact rows_64
    · exact rows_80
    · exact rows_96
    · exact rows_112
    · exact rows_128
    · exact rows_144
    · exact rows_160
    · exact rows_176
    · exact rows_192
    · exact rows_208
    · exact rows_224
    · exact rows_240
    · exact rows_256
    · exact rows_272
    · exact rows_288
    · exact rows_304
  have hh := h (b/16) (by omega) (b%16) (by omega) c hc
  rw [← pow_add, show b/16*16+b%16 = b by omega] at hh
  exact hh

/-- The six-step bound is sharp: 64827 goes through 2688, 768, 336, 54 and 20. -/
private theorem box_sharp : (digitProduct^[5]) (3^3*7^4) = 20 ∧
    (digitProduct^[6]) (3^3*7^4) = 0 := by decide


private lemma profile_product (L : List ℕ) (hd : ∀ d ∈ L, d < 10 ∧ d ≠ 0 ∧ d ≠ 5) :
    L.prod = 2^(L.count 2 + 2*L.count 4 + L.count 6 + 3*L.count 8) *
      3^(L.count 3 + L.count 6 + 2*L.count 9) * 7^(L.count 7) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have h := hd d List.mem_cons_self
    obtain ⟨hlt,hzero,hfive⟩ := h
    have ht := ih (fun a ha => hd a (List.mem_cons_of_mem d ha))
    rw [List.prod_cons,ht]
    interval_cases d <;> first | omega | (simp [pow_add, pow_mul] <;> ring)

private lemma five_invariant {n : ℕ} (h : 5 ∣ n) : 5 ∣ digitProduct n := by
  by_cases hz : n = 0
  · simp [hz,digitProduct]
  rw [product_digits _ hz, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), List.prod_cons]
  exact dvd_mul_of_dvd_left (by omega : 5 ∣ n%10) _

private lemma zero_later {n j k : ℕ} (hz : (digitProduct^[j]) n = 0) (hj : j ≤ k) :
    (digitProduct^[k]) n = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm, Function.iterate_add_apply,hz]
  exact (show Function.IsFixedPt digitProduct 0 from rfl).iterate _

private lemma odd_chain {m : ℕ} (hm : 5 ∣ m) (h : (digitProduct^[9]) m ≠ 0) :
    ∀ j < 8, ∀ d ∈ Nat.digits 10 ((digitProduct^[j]) m), d%2 = 1 := by
  intro j hj d hd
  let a := (digitProduct^[j]) m
  have hinv (i : ℕ) : 5 ∣ (digitProduct^[i]) m := by
    induction i with
    | zero => exact hm
    | succ i ih => simpa only [Function.iterate_succ_apply'] using five_invariant ih
  by_contra hn
  have heven : 2 ∣ d := by omega
  have hzero : a ≠ 0 := fun ha => h (zero_later ha (by omega : j ≤ 9))
  have htwo : 2 ∣ digitProduct a := heven.trans (by rw [product_digits _ hzero]; exact List.dvd_prod hd)
  have hk := product_zero_if_ten_dvd _ ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
    htwo (five_invariant (hinv j)))
  apply h (zero_later (j := j+2) ?_ (by omega))
  simpa only [Function.iterate_succ_apply'] using hk

theorem main : H1 → H2 → OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1.H1 := by
  intro five other b c
  let n := 3^b*7^c
  have hn : n ≠ 0 := by dsimp [n]; positivity
  by_cases hbox : max b c < 320
  · have hh := finite_box b (by omega) c (by omega)
    have hf : Function.IsFixedPt digitProduct ((digitProduct^[6]) (3^b*7^c)) :=
      digit_product_eq_of_lt_ten hh
    rw [show 10 = 4+6 by decide, Function.iterate_add_apply, (hf.iterate 4).eq]
    exact hh
  have hlarge : 320 ≤ max b c := by omega
  change (digitProduct^[9]) (digitProduct n) < 10
  by_cases hfinal : (digitProduct^[9]) (digitProduct n) = 0
  · omega
  have htwo : digitProduct (digitProduct n) ≠ 0 :=
    fun hz => hfinal (zero_later (j := 1) hz (by decide))
  have hsur := surviving_digits htwo
  by_cases hfive : 5 ∈ Nat.digits 10 n
  · have ho : ∀ d ∈ Nat.digits 10 n, d%2 = 1 :=
      hsur.resolve_right (fun hf => (hf 5 hfive).2 rfl)
    have h5 : 5 ∣ digitProduct n := by rw [product_digits _ hn]; exact List.dvd_prod hfive
    exact five b c hlarge hfive ho (odd_chain h5 hfinal)
  · have h1 : digitProduct n ≠ 0 := fun hz => htwo (by rw [hz]; rfl)
    have hz : 0 ∉ Nat.digits 10 n := fun hd => h1 ((product_digits _ hn).trans (List.prod_eq_zero hd))
    have hf (d) (hd : d ∈ Nat.digits 10 n) : d ≠ 0 ∧ d ≠ 5 :=
      ⟨fun he => hz (he ▸ hd), fun he => hfive (he ▸ hd)⟩
    have he := (product_digits _ hn).trans (profile_product _ (fun d hd =>
      ⟨Nat.digits_lt_base (by decide) hd, hf d hd⟩))
    have hz' : 0 ∉ Nat.digits 10 (digitProduct n) :=
      fun hd => htwo ((product_digits _ h1).trans (List.prod_eq_zero hd))
    rw [he] at hz' ⊢
    exact other b c hlarge hf hz'

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1
