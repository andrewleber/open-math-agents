import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-!
# Harmonic conics and paired circles over a marked chord

The published count in section 3 of arXiv:1402.6276 allows an edge-sharing
collision to witness several five-sets. Here such collisions are counted
separately. If E counts equal triangle pairs sharing an edge and D counts
pairs meeting in one point, the covering inequality is 435897 ≤ 33E + D.
In each vertex and color link write m for its edges and k for its degree-two
vertices. Then 2m ≤ 36+k and m ≤ 36 give 2 choose(m,2) ≤ 17m+18k.
The link edge counts sum to 23310 and the k counts sum to 2E. Thus
D ≤ 198135+16E and E ≥ 4853, more than seven per chord on average.

A separate ordered selection theorem on a rectangular hyperbola gives H1.
Its seven-point version uses the fact that two disjoint parameter pairs can
have equal triangle weights at at most one apex on one canonical arc.
The residual H3 combines the resulting conic sparsity with the marked chord.

The radius coloring below is the argument of merged PRs 1550 and 4882,
also used in the second root reduction. The reflected-center lemmas are
from problem-board note 673063, adapting the argument in PR 126165.
-/
-- uses note #673063
open Erdos827 EuclideanGeometry Finset

namespace OMA.HarmonicChord.Geometry

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.HarmonicChord.Geometry

open Erdos827 EuclideanGeometry Finset OMA.HarmonicChord.Geometry in
theorem OMA.HarmonicChord.radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ,
    (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2 := by
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3
open Erdos827 EuclideanGeometry Finset
open scoped Classical

private lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    have reflect (y z : ℝ²) : dist (y + z - x) y = dist x z := by
      rw [dist_comm x z, dist_eq_norm, dist_eq_norm]
      congr 1; abel
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflect p q).trans hy) haq hbq
    rw [add_comm p q, reflect, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso; apply hab; ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      simp only [PiLp.add_apply, PiLp.sub_apply] at H K
      linarith
  · rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

private lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e; subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)


/-- A harmonic conic with nonzero quadratic part includes the rectangular hyperbolas
and pairs of perpendicular lines in arbitrary Euclidean coordinates. -/
def H1 : Prop := ∀ m n L K C : ℝ, (m ≠ 0 ∨ n ≠ 0) → ∀ X : Finset ℝ²,
  (∀ p ∈ X, m*((p 0)^2-(p 1)^2)+2*n*p 0*p 1+L*p 0+K*p 1=C) → 25 ≤ X.card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- In an abstract triple coloring with at most two completions per pair and color,
the absence of a rainbow five forces eight doubled colors at the same pair. -/
def H2 : Prop := ∀ (X : Finset ℝ²) (c : Finset ℝ² → ℝ), X.card = 37 →
  (∀ E ⊆ X, E.card = 2 → ∀ r, ((X \ E).filter (fun z => c (insert z E) = r)).card ≤ 2) →
  (∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) ∨
  ∃ E ⊆ X, E.card = 2 ∧ ∃ R : Finset ℝ, 8 ≤ R.card ∧
    ∀ r ∈ R, 2 ≤ ((X \ E).filter (fun z => c (insert z E) = r)).card

/-- The geometric residual has sixteen apexes paired over a single marked chord.
Each pair lies on two circles with opposite centers about its midpoint. Every
harmonic conic with nonzero quadratic part contains at most twenty-four points. -/
def H3 : Prop := ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ m n L K C : ℝ, (m ≠ 0 ∨ n ≠ 0) →
    (X.filter (fun p => m*((p 0)^2-(p 1)^2)+2*n*p 0*p 1+L*p 0+K*p 1=C)).card ≤ 24) →
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ R : Finset ℝ, 8 ≤ R.card →
  (∀ r ∈ R, ∃ p ∈ X \ {a,b}, ∃ q ∈ X \ {a,b}, p ≠ q ∧ ∃ o : ℝ²,
    (∀ z ∈ ({a,b,p} : Finset ℝ²), dist z o = r) ∧
    (∀ z ∈ ({a,b,q} : Finset ℝ²), dist z (a+b-o) = r)) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  classical
  intro conics counting residual
  apply n_le
  intro X size gp
  by_contra no
  have thin (m n L K C : ℝ) (nontriv : m ≠ 0 ∨ n ≠ 0) :
      (X.filter (fun p => m*((p 0)^2-(p 1)^2)+2*n*p 0*p 1+L*p 0+K*p 1=C)).card ≤ 24 := by
    by_contra! many
    obtain ⟨Y,sub,sz,good⟩ := conics m n L K C nontriv _
      (fun p hp => (mem_filter.mp hp).2) many
    exact no ⟨Y,sub.trans (filter_subset _ _),sz,good⟩
  obtain ⟨c,track,cap⟩ := OMA.HarmonicChord.radius_coloring X gp
  rcases counting X c size cap with ⟨Y,sub,sz,inj⟩|⟨E,sub,two,R,rich,double⟩
  · apply no
    refine ⟨Y,sub,sz,?_⟩
    intro T ht U hu st su ne r hT hU
    exact ne (inj (mem_powersetCard.mpr ⟨ht,st⟩) (mem_powersetCard.mpr ⟨hu,su⟩)
      (((track T (ht.trans sub) st r).mpr hT).trans ((track U (hu.trans sub) su r).mpr hU).symm))
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    have ha : a ∈ X := sub (by simp)
    have hb : b ∈ X := sub (by simp)
    apply no (residual X size gp thin a ha b hb ab R rich ?_)
    intro r hr
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (double r hr)
    have get (z) (hz : z ∈ (X \ {a,b}).filter (fun t => c (insert t {a,b}) = r)) :
        z ∈ X \ {a,b} ∧ ∃ o : ℝ², ∀ w ∈ ({a,b,z} : Finset ℝ²), dist w o = r := by
      obtain ⟨hx,hc⟩ := mem_filter.mp hz
      obtain ⟨zx,ze⟩ := mem_sdiff.mp hx
      have t := (track (insert z {a,b}) (insert_subset zx sub)
        (by rw [card_insert_of_notMem ze,card_pair ab]) r).mp hc
      have ord : insert z ({a,b} : Finset ℝ²) = {a,b,z} := by ext w; simp; tauto
      exact ⟨hx,ord ▸ t⟩
    obtain ⟨pm,o,ho⟩ := get p hp
    obtain ⟨qm,o',ho'⟩ := get q hq
    have px := (mem_sdiff.mp pm).1
    have qx := (mem_sdiff.mp qm).1
    have pe := (mem_sdiff.mp pm).2
    have qe := (mem_sdiff.mp qm).2
    have cd : ({a,p,b,q} : Finset ℝ²).card = 4 := by
      have ap : a ≠ p := fun h => pe (by simp [h])
      have aq : a ≠ q := fun h => qe (by simp [h])
      have pb : p ≠ b := fun h => pe (by simp [h])
      have bq : b ≠ q := fun h => qe (by simp [h])
      rw [card_insert_of_notMem (by simp [ap,ab,aq]),card_insert_of_notMem (by simp [pb,pq]),card_pair bq]
    have ord : ({a,p,b} : Finset ℝ²) = {a,b,p} := by ext w; simp; tauto
    have diff := centres_ne (o := o) (o' := o') gp.2 ha px hb qx cd (ord.symm ▸ ho) ho'
    have e := chord_sum ab diff (ho a (by simp)) (ho' a (by simp)) (ho b (by simp)) (ho' b (by simp))
    have center : a+b-o=o' := by rw [e]; abel
    exact ⟨p,pm,q,qm,pq,o,ho,by simpa only [center] using ho'⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3
