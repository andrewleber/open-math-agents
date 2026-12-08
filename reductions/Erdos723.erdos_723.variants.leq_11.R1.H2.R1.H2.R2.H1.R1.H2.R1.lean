import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @andrewleber

/-!
Turn the indexed rows of the abstract hyperoval into an unlabelled packing.
For each of eleven omitted vertices there are 9·7·5·3·1 = 945 candidate rows.
The first family of clauses covers every eligible edge for each omitted vertex.
The second forbids selecting two rows that contain the same disjoint edge pair.
Thus the remaining search has 10,395 candidate rows and needs no permutation
of the 99 row indices.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  let cat := Nat.rec (motive := fun _ => Finset (Fin 12) → Finset (Finset (Finset (Fin 12))))
    (fun v => if v = ∅ then {∅} else ∅)
    (fun _ prev v => if hv : v.Nonempty then
      let a := v.min' hv
      (v.erase a).biUnion fun b => (prev ((v.erase a).erase b)).image
        (fun m => insert ({a,b} : Finset (Fin 12)) m)
    else ∅)
  ∀ k (v : Finset (Fin 12)) (m : Finset (Finset (Fin 12))), v.card = 2*k →
    (∀ e ∈ m, e.card = 2 ∧ e ⊆ v) →
    (∀ i ∈ v, ∃! e, e ∈ m ∧ i ∈ e) → m ∈ cat k v

def H2 : Prop :=
  let cat := Nat.rec (motive := fun _ => Finset (Fin 12) → Finset (Finset (Finset (Fin 12))))
    (fun v => if v = ∅ then {∅} else ∅)
    (fun _ prev v => if hv : v.Nonempty then
      let a := v.min' hv
      (v.erase a).biUnion fun b => (prev ((v.erase a).erase b)).image
        (fun m => insert ({a,b} : Finset (Fin 12)) m)
    else ∅)
  ¬ ∃ s : Finset (Fin 12 × Finset (Finset (Fin 12))),
    (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ∈ cat 5 ((univ.erase 0).erase x.1)) ∧
    (∀ j : Fin 12, j ≠ 0 → ∀ e : Finset (Fin 12),
      e.card = 2 → 0 ∉ e → j ∉ e → ∃ x ∈ s, x.1 = j ∧ e ∈ x.2) ∧
    (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → 0 ∉ e → 0 ∉ f →
      Disjoint e f → ∀ x ∈ s, ∀ y ∈ s, e ∈ x.2 → f ∈ x.2 → e ∈ y.2 → f ∈ y.2 → x = y)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro complete exclude
  rintro ⟨mate, rows, ⟨nonzero, edges, matching, covers, pairs⟩, _⟩
  let tag (t : Fin 99) := (mate t, rows t)
  apply exclude
  refine ⟨univ.image tag, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    refine ⟨nonzero t, complete 5 _ _ ?_ ?_ ?_⟩
    · have hj : mate t ∈ (univ : Finset (Fin 12)).erase 0 := by simp [nonzero t]
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ (0 : Fin 12))]
      decide
    · intro e he
      obtain ⟨sz, za, ma⟩ := edges t e he
      exact ⟨sz, fun i hi => mem_erase.mpr ⟨fun h => ma (by change i = mate t at h; simpa only [← h] using hi),
        mem_erase.mpr ⟨fun h => za (h ▸ hi), mem_univ i⟩⟩⟩
    · intro i hi
      exact matching t i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  · intro j hj e sz nz ne
    obtain ⟨t, ht, _⟩ := covers j hj e sz nz ne
    exact ⟨tag t, mem_image_of_mem tag (mem_univ t), ht⟩
  · intro e f he hf ze zf dis x hx y hy ex fx ey fy
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    obtain ⟨_, _, unique⟩ := pairs e f he hf ze zf dis
    exact congrArg tag ((unique t ⟨ex, fx⟩).trans (unique u ⟨ey, fy⟩).symm)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1
