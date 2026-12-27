import Formalizations.MeetingMADNamed.NamedDescriptive

/-!
# Global graph ideals contain Fin and are tall

Every infinite graph has an infinite star or an infinite matching.
Both are explicitly two-colorable, which also proves tallness of the
larger bounded-clique ideal.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics

theorem edge_eq_pair {e : GlobalEdge 2} {x y : ℕ}
    (hx : x ∈ e.val) (hy : y ∈ e.val) (hne : x ≠ y) :
    e.val = {x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  · rw [e.property]
    simp [hne]

theorem graphFC_finite {S : Set (GlobalEdge 2)} (hS : S.Finite) :
    graphFCIdeal.Small (· ∈ S) := by
  classical
  let V := ⋃ e ∈ S, (↑e.val : Set ℕ)
  have hV : V.Finite := hS.biUnion (fun e _ => e.val.finite_toSet)
  let c : ℕ → ℕ := fun x => if x ∈ V then x else 0
  refine ⟨c,?_ ,?_⟩
  · apply (hV.insert 0).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ V <;> simp [c,h]
  · intro e he x hx y hy hxy
    have hxV : x ∈ V := Set.mem_iUnion₂.mpr ⟨e,he,hx⟩
    have hyV : y ∈ V := Set.mem_iUnion₂.mpr ⟨e,he,hy⟩
    simpa [c,hxV,hyV] using hxy

theorem graphBC_finite {S : Set (GlobalEdge 2)} (hS : S.Finite) :
    graphBCIdeal.Small (· ∈ S) :=
  graphFC_small_implies_BC (graphFC_finite hS)

def edgeStar (S : Set (GlobalEdge 2)) (v : ℕ) :=
  {e ∈ S | v ∈ e.val}

theorem star_colorable (S : Set (GlobalEdge 2)) (v : ℕ) :
    graphFCIdeal.Small (· ∈ edgeStar S v) := by
  classical
  let c : ℕ → ℕ := fun x => if x = v then 0 else 1
  refine ⟨c,?_ ,?_⟩
  · apply (Set.finite_singleton (1 : ℕ)).insert 0 |>.subset
    rintro _ ⟨x,rfl⟩
    by_cases h : x = v <;> simp [c,h]
  · intro e he x hx y hy hxy
    by_contra hne
    have heq := edge_eq_pair hx hy hne
    have hv := he.2
    rw [heq,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [c,hne,Ne.symm hne] at hxy
    · simp [c,hne,Ne.symm hne] at hxy

theorem fresh_disjoint_edge {S : Set (GlobalEdge 2)} (hS : S.Infinite)
    (hfin : ∀ v, (edgeStar S v).Finite) (F : Finset (GlobalEdge 2)) :
    ∃ e ∈ S, ∀ a ∈ F, Disjoint (↑e.val : Set ℕ) ↑a.val := by
  classical
  let Bad := ⋃ a ∈ F, ⋃ v ∈ a.val, edgeStar S v
  have hBad : Bad.Finite := F.finite_toSet.biUnion
    (fun a _ => a.val.finite_toSet.biUnion (fun v _ => hfin v))
  have hnot : ¬ S ⊆ Bad := fun h => hS (hBad.subset h)
  obtain ⟨e,he,heB⟩ := Set.not_subset.mp hnot
  refine ⟨e,he,?_⟩
  intro a ha
  apply Set.disjoint_left.mpr
  intro v hv ha'
  exact heB (Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨v,ha',he,hv⟩⟩)

theorem exists_infinite_matching {S : Set (GlobalEdge 2)} (hS : S.Infinite)
    (hfin : ∀ v, (edgeStar S v).Finite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ e ∈ T, ∀ a ∈ T, e ≠ a → Disjoint (↑e.val : Set ℕ) ↑a.val := by
  classical
  choose next hnext hdis using (fresh_disjoint_edge hS hfin)
  let F : ℕ → Finset (GlobalEdge 2) := Nat.rec ∅ (fun _ U => insert (next U) U)
  let e : ℕ → GlobalEdge 2 := fun n => next (F n)
  have hF : Monotone F := monotone_nat_of_le_succ (fun n => Finset.subset_insert _ _)
  have hm {i j : ℕ} (hij : i < j) : e i ∈ F j := by
    have hi : e i ∈ F (i+1) := by
      change next (F i) ∈ insert (next (F i)) (F i)
      simp
    exact hF hij hi
  have hpair {i j : ℕ} (hij : i < j) : Disjoint (↑(e j).val : Set ℕ) ↑(e i).val :=
    hdis (F j) _ (hm hij)
  have hpairNe {i j : ℕ} (hij : i ≠ j) : Disjoint (↑(e i).val : Set ℕ) ↑(e j).val := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hpair h).symm
    · exact hpair h
  have hinj : Function.Injective e := by
    intro i j h
    by_contra hn
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (e i).val.card by rw [(e i).property]; decide)
    have hdis' := hpairNe hn
    exact Set.disjoint_left.mp hdis' hv (h ▸ hv)
  refine ⟨Set.range e,?_ ,Set.infinite_range_of_injective hinj,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hnext (F i)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    exact hpairNe (fun he => hn (congrArg e he))

theorem matching_colorable (T : Set (GlobalEdge 2))
    (hpair : ∀ e ∈ T, ∀ a ∈ T, e ≠ a → Disjoint (↑e.val : Set ℕ) ↑a.val) :
    graphFCIdeal.Small (· ∈ T) := by
  classical
  let isMin (x : ℕ) := ∃ e ∈ T, x ∈ e.val ∧ ∀ y ∈ e.val, x ≤ y
  let c : ℕ → ℕ := fun x => if isMin x then 0 else 1
  have hdiff (e : GlobalEdge 2) (he : e ∈ T) (x y : ℕ)
      (hx : x ∈ e.val) (hy : y ∈ e.val) (hlt : x < y) : c x = 0 ∧ c y = 1 := by
    have hp := edge_eq_pair hx hy hlt.ne
    have hxMin : isMin x := by
      refine ⟨e,he,hx,?_⟩
      intro z hz
      rw [hp,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact hlt.le
    have hyNot : ¬ isMin y := by
      rintro ⟨a,ha,hya,hyLeast⟩
      have heq : a = e := by
        by_contra hn
        exact Set.disjoint_left.mp (hpair a ha e he hn) hya hy
      subst a
      exact not_le_of_gt hlt (hyLeast x hx)
    exact ⟨by simp [c,hxMin],by simp [c,hyNot]⟩
  refine ⟨c,?_ ,?_⟩
  · apply (Set.finite_singleton (1 : ℕ)).insert 0 |>.subset
    rintro _ ⟨x,rfl⟩
    by_cases h : isMin x <;> simp [c,h]
  · intro e he x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨hx0,hy1⟩ := hdiff e he x y hx hy hlt
      rw [hx0,hy1] at hxy
      omega
    · obtain ⟨hy0,hx1⟩ := hdiff e he y x hy hx hlt
      rw [hx1,hy0] at hxy
      omega

theorem graphFCIdeal_tall : graphFCIdeal.Tall := by
  classical
  intro S hS
  by_cases h : ∃ v, (edgeStar S v).Infinite
  · obtain ⟨v,hv⟩ := h
    exact ⟨edgeStar S v,fun _ he => he.1,hv,star_colorable S v⟩
  · have hfin : ∀ v, (edgeStar S v).Finite := by
      intro v
      by_contra hn
      exact h ⟨v,hn⟩
    obtain ⟨T,hTS,hT,hpair⟩ := exists_infinite_matching hS hfin
    exact ⟨T,hTS,hT,matching_colorable T hpair⟩

theorem graphBCIdeal_tall : graphBCIdeal.Tall := by
  intro S hS
  obtain ⟨T,hTS,hT,hsmall⟩ := graphFCIdeal_tall S hS
  exact ⟨T,hTS,hT,graphFC_small_implies_BC hsmall⟩

end Formalizations.MeetingMAD

