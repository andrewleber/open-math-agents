import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Credit: @andrewleber

open Finset

private def catalogue := Nat.rec (motive := fun _ => Finset (Fin 12) → Finset (Finset (Finset (Fin 12))))
    (fun v => if v = ∅ then {∅} else ∅)
    (fun _ prev v => if hv : v.Nonempty then
      let a := v.min' hv
      (v.erase a).biUnion fun b => (prev ((v.erase a).erase b)).image
        (fun m => insert ({a,b} : Finset (Fin 12)) m)
    else ∅)

private theorem catalog_complete (k : Nat) (v : Finset (Fin 12)) (m : Finset (Finset (Fin 12)))
    (size : v.card = 2*k) (edges : ∀ e ∈ m, e.card = 2 ∧ e ⊆ v)
    (covers : ∀ i ∈ v, ∃! e, e ∈ m ∧ i ∈ e) : m ∈ catalogue k v := by
  classical
  induction k generalizing v m with
  | zero =>
    have vz : v = ∅ := card_eq_zero.mp (by simpa using size)
    subst v
    have mz : m = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro e he
      obtain ⟨sz, sub⟩ := edges e he
      have en : e.Nonempty := card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := en
      exact notMem_empty _ (sub ha))
    simp [catalogue, mz]
  | succ k ih =>
    have hv : v.Nonempty := card_pos.mp (by omega)
    let a := v.min' hv
    have av : a ∈ v := min'_mem _ _
    obtain ⟨e, ⟨em, ae⟩, _⟩ := covers a av
    obtain ⟨sz, sub⟩ := edges e em
    obtain ⟨x, y, xy, hs⟩ := card_eq_two.mp sz
    have hasB : ∃ b, b ≠ a ∧ e = {a,b} := by
      rw [hs] at ae ⊢
      rcases mem_insert.mp ae with h | h
      · rw [h]
        exact ⟨y, xy.symm, rfl⟩
      · have h' := mem_singleton.mp h
        exact ⟨x, by simpa [h'] using xy, by rw [h', pair_comm]⟩
    obtain ⟨b, ba, pair⟩ := hasB
    have be : b ∈ e := by simp [pair]
    have bv := sub be
    have bv' : b ∈ v.erase a := mem_erase.mpr ⟨ba, bv⟩
    have unique {c : Fin 12} (hc : c ∈ e) {f : Finset (Fin 12)} (hf : f ∈ m)
        (hcf : c ∈ f) : f = e := (covers c (sub hc)).unique ⟨hf,hcf⟩ ⟨em,hc⟩
    have tailMem : m.erase e ∈ catalogue k ((v.erase a).erase b) := by
      apply ih
      · rw [card_erase_of_mem bv', card_erase_of_mem av]
        omega
      · intro f hf
        obtain ⟨ne, fm⟩ := mem_erase.mp hf
        refine ⟨(edges f fm).1, fun i hi => mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (edges f fm).2 hi⟩⟩⟩
        · rintro rfl
          exact ne (unique be fm hi)
        · rintro rfl
          exact ne (unique ae fm hi)
      · intro i hi
        obtain ⟨ib, hi⟩ := mem_erase.mp hi
        obtain ⟨ia, iv⟩ := mem_erase.mp hi
        obtain ⟨f, ⟨fm, hif⟩, only⟩ := covers i iv
        have fe : f ≠ e := by
          rintro rfl
          simp [pair, ia, ib] at hif
        exact ⟨f, ⟨mem_erase.mpr ⟨fe,fm⟩,hif⟩, fun g hg =>
          only g ⟨mem_of_mem_erase hg.1, hg.2⟩⟩
    change m ∈ (if hv' : v.Nonempty then _ else ∅)
    rw [dif_pos hv]
    refine mem_biUnion.mpr ⟨b, bv', mem_image.mpr ⟨m.erase e, tailMem, ?_⟩⟩
    change insert ({a,b} : Finset (Fin 12)) (m.erase e) = m
    rw [← pair, insert_erase em]

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := catalog_complete
