import InfinitaryCombinatorics.PCF.SingleColumnThinning
import InfinitaryCombinatorics.PCF.FirstSupportCut
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Simultaneous thinning of finitely many columns

A small support on a finite rectangle of columns yields a small support
on one column. The projection costs no extra coordinates. Successive
restrictions of the row set can therefore enforce the bound on the whole
rectangle without assuming that the full product is progressive.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u

variable {X Y : Type u} {r : X × Y → Cardinal.{u}} {κ τ u₀ : Cardinal.{u}}

/-- A cofinality supported on finitely many columns is already supported
on a single column, with the same bound on the size of the witness. -/
theorem SmallOn.finite_column {S : Set X} {U : Set Y}
    (w : SmallOn r κ (S ×ˢ U) τ) (fin : U.Finite)
    (hr : ∀ i, (r i).IsRegular) (large : ∀ i, κ < r i) :
    ∃ y ∈ U, SmallOn (fun x => r (x,y)) κ S τ := by
  induction U,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i,hi,_⟩ := w.onSupport.lower hr
    exact False.elim hi.2
  | @insert y U _ _ ih =>
    obtain ⟨A,sub,small,supp⟩ := w
    let F := {p : X × Y | p.2 = y}
    rcases supp.split F with hit | rest
    · let B := Prod.fst '' (A ∩ F)
      have size : #B ≤ κ :=
        mk_image_le.trans ((mk_le_mk_of_subset inter_subset_left).trans small)
      have inside : B ⊆ S := by
        rintro _ ⟨p,hp,rfl⟩
        exact (sub hp.1).1
      let f (x : X) := (x,y)
      have back : A ∩ F ⊆ f '' B := by
        rintro ⟨x,z⟩ ⟨ha,hz⟩
        change z = y at hz
        subst z
        exact ⟨x,⟨(x,y),⟨ha,rfl⟩,rfl⟩,rfl⟩
      exact ⟨y,mem_insert _ _,B,inside,size,
        (onSupport_image_local f hr B (fun x _ => size.trans_lt (large (f x)))).mp
          (hit.mono back)⟩
    · have inside : A \ F ⊆ S ×ˢ U := by
        intro p hp
        exact ⟨(sub hp.1).1,(mem_insert_iff.mp (sub hp.1).2).resolve_left hp.2⟩
      obtain ⟨z,hz,hw⟩ := ih ⟨A \ F,inside,(mk_le_mk_of_subset sdiff_subset).trans small,rest⟩
      exact ⟨z,mem_insert_of_mem _ hz,hw⟩

variable [Finite Y]

/-- Thin each successive column on the uncountable set left by the
previous columns. Earlier bounds persist by monotonicity of support. -/
theorem QuietThrough.finite_columns (h : QuietThrough u₀)
    (many : ¬ (Set.univ : Set X).Countable) (hr : ∀ i, (r i).IsRegular)
    (large : ∀ i, ℵ₁ < r i) (bound : ∀ i, r i ≤ u₀) :
    ∃ S : Set X, ¬ S.Countable ∧ ∀ τ, SmallOn r ℵ₀ (S ×ˢ Set.univ) τ → τ ≤ u₀ := by
  have thin (U : Set Y) (fin : U.Finite) :
      ∃ S : Set X, ¬ S.Countable ∧
        ∀ y ∈ U, ∀ τ, SmallOn (fun x => r (x,y)) ℵ₀ S τ → τ ≤ u₀ := by
    induction U,fin using Set.Finite.induction_on with
    | empty => exact ⟨Set.univ,many,fun _ hy => False.elim hy⟩
    | @insert y U _ _ ih =>
      obtain ⟨S,hs,good⟩ := ih
      obtain ⟨T,sub,ht,next⟩ := h.single_column_on (r := fun x => r (x,y)) S hs
        (fun x => hr (x,y)) (fun x => large (x,y)) (fun x => bound (x,y))
      refine ⟨T,ht,fun z hz τ w => ?_⟩
      rcases mem_insert_iff.mp hz with rfl | old
      · exact next τ w
      exact good z old τ (w.mono sub)
  obtain ⟨S,hs,good⟩ := thin Set.univ finite_univ
  refine ⟨S,hs,fun τ w => ?_⟩
  obtain ⟨y,hy,hw⟩ := w.finite_column finite_univ hr (fun i => aleph0_lt_aleph_one.trans (large i))
  exact good y hy τ hw

/-- On countably many rows the entire rectangle is a countable support. -/
theorem QuietThrough.countable_rows (h : QuietThrough u₀)
    (many : ¬ (Set.univ : Set X).Countable) (hr : ∀ i, (r i).IsRegular)
    (large : ∀ i, ℵ₁ < r i) (bound : ∀ i, r i ≤ u₀) :
    ∃ S : Set X, S.Countable ∧ S.Infinite ∧ ∀ τ, OnSupport r (S ×ˢ Set.univ) τ → τ ≤ u₀ := by
  obtain ⟨T,ht,good⟩ := h.finite_columns many hr large bound
  obtain ⟨S,sub,hc,hi⟩ := (show T.Infinite from fun f => ht f.countable).exists_subset_countable_infinite
  refine ⟨S,hc,hi,fun τ w => good τ ⟨S ×ˢ Set.univ,?_,?_,w⟩⟩
  · exact fun _ hx => ⟨sub hx.1,hx.2⟩
  exact (hc.prod (countable_univ (α := Y))).le_aleph0

end InfinitaryCombinatorics.PCF
