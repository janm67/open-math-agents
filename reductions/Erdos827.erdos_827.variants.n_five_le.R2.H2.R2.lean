import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H2.R2 of step Erdos827.erdos_827.variants.n_five_le.R2.H2
-- Credit: @janm67

open Erdos827 EuclideanGeometry Finset

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2

-- Local obstruction, with all four sites inside A.
def H1 : Prop := ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ A ⊆ X, 19 ≤ A.card →
    (∃ Y ⊆ A, Y.card = 5 ∧ HasDistinctCircumradii Y) ∨
    (∃ Q ⊆ A, Q.card = 4 ∧ ∃ T ⊆ Q, ∃ U ⊆ Q, T.card = 3 ∧ U.card = 3 ∧
        T ≠ U ∧ (T ∩ U).card = 2 ∧ ∃ r : ℝ, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)

-- The rich-radius case with five disjoint collisions avoiding both marked sites.
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
           (∃ s : ℝ, 13 ≤ (fan s).card) →
           ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →
           (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) →
           (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r) → (∃ M : Finset (Finset ℝ²), M.card = 5 ∧
             (∀ Q ∈ M, Q ⊆ X \ D ∧ Q.card = 4 ∧
               ∃ T ⊆ Q, ∃ U ⊆ Q, T.card = 3 ∧ U.card = 3 ∧
                 T ≠ U ∧ (T ∩ U).card = 2 ∧ ∃ r : ℝ, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ∧
             (∀ Q ∈ M, ∀ U ∈ M, Q ≠ U → Disjoint Q U)) →
           ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

lemma packFour (X : Finset ℝ²) (P : Finset ℝ² → Prop)
    (findQ : ∀ A ⊆ X, 19 ≤ A.card → ∃ Q ⊆ A, Q.card = 4 ∧ P Q)
    (k : ℕ) (A : Finset ℝ²) (sub : A ⊆ X) (size : 15 + 4*k ≤ A.card) :
    ∃ M : Finset (Finset ℝ²), M.card = k ∧
      (∀ Q ∈ M, Q ⊆ A ∧ Q.card = 4 ∧ P Q) ∧
      (∀ Q ∈ M, ∀ U ∈ M, Q ≠ U → Disjoint Q U) := by
  classical
  induction k generalizing A with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨Q,hQ,cQ,pQ⟩ := findQ A sub (by omega)
    have smaller : A \ Q ⊆ A := fun _ h => (Finset.mem_sdiff.mp h).1
    have sz : 15 + 4*k ≤ (A \ Q).card := by
      rw [Finset.card_sdiff_of_subset hQ]
      omega
    obtain ⟨M,cm,ok,pw⟩ := ih (A \ Q) (smaller.trans sub) sz
    have sep : ∀ U ∈ M, Disjoint Q U := by
      intro U hu
      exact Finset.disjoint_left.mpr fun _ h u =>
        (Finset.mem_sdiff.mp ((ok U hu).1 u)).2 h
    have fresh : Q ∉ M := by
      intro h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
      exact Finset.disjoint_left.mp (sep Q h) hx hx
    refine ⟨insert Q M, by rw [Finset.card_insert_of_notMem fresh, cm], ?_, ?_⟩
    · intro U hu
      rcases Finset.mem_insert.mp hu with rfl | m
      · exact ⟨hQ,cQ,pQ⟩
      exact ⟨(ok U m).1.trans smaller,(ok U m).2⟩
    · intro U hu V hv ne
      rcases Finset.mem_insert.mp hu with e | m
      · subst U
        rcases Finset.mem_insert.mp hv with e | n
        · exact False.elim (ne e.symm)
        exact sep V n
      rcases Finset.mem_insert.mp hv with e | n
      · subst V
        exact (sep U m).symm
      exact pw U m V n ne

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2.H2 := by
  classical
  intro small rich
  dsimp only [OMA.R_Erdos827_erdos_827_variants_n_five_le_R2.H2]
  intro X cX gp a ha dense D hd C cc supports off
  by_contra no
  let P := fun Q : Finset ℝ² => ∃ T ⊆ Q, ∃ U ⊆ Q, T.card = 3 ∧ U.card = 3 ∧
        T ≠ U ∧ (T ∩ U).card = 2 ∧ ∃ r : ℝ, OnCircleOfRadius T r ∧ OnCircleOfRadius U r
  have localQ : ∀ A ⊆ X, 19 ≤ A.card → ∃ Q ⊆ A, Q.card = 4 ∧ P Q := by
    intro A sub size
    rcases small X cX gp A sub size with ⟨Y,sy,cy,hy⟩ | collision
    · exact False.elim (no ⟨Y,sy.trans sub,cy,hy⟩)
    exact collision
  obtain ⟨sd,cd⟩ := Finset.mem_powersetCard.mp hd
  have dx : D ⊆ X := fun _ h => (Finset.mem_erase.mp (sd h)).2
  have enough : 15 + 4*5 ≤ (X \ D).card := by
    have eq := Finset.card_sdiff_of_subset dx
    omega
  have packed := packFour X P localQ 5 (X \ D) (fun _ h => (Finset.mem_sdiff.mp h).1) enough
  exact no (rich X cX gp a ha dense D hd C cc supports off packed)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2
