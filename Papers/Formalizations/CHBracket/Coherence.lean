import Formalizations.CHBracket.Tower

/-!
# Extension through all cuts and the projection inequality

The least missing cut of a maximal coherent initial segment would
allow the extension from `Tower`. The resulting maps commute with all
inclusions. Projection in the other direction gives an inequality.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Marks
open Forcing Set
noncomputable section
universe u v
variable {I : Type v} [LinearOrder I] {A B : System.{u} I} (M : Marks A B)

def Initial (S : Set M.Entry) : Prop :=
  ∀ x ∈ S, ∀ i < x.1, ∃ g : M.MapAt i, (⟨i,g⟩ : M.Entry) ∈ S

theorem maximal : ∃ S, Maximal (fun S => M.Coherent S ∧ M.Initial S) S := by
  refine zorn_subset {S : Set M.Entry | M.Coherent S ∧ M.Initial S} ?_
  intro c sub chain
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
  · rintro x ⟨S,hS,hx⟩ y ⟨T,hT,hy⟩ l
    rcases chain.total hS hT with le|le
    · exact (sub hT).1 x (le hx) y hy l
    exact (sub hS).1 x hx y (le hy) l
  rintro x ⟨S,hS,hx⟩ i l
  obtain ⟨g,hg⟩ := (sub hS).2 x hx i l
  exact ⟨g,mem_sUnion.mpr ⟨S,hS,hg⟩⟩

structure Tower where
  atLevel : ∀ i, M.MapAt i
  coherent : ∀ {i j} (l : i ≤ j), M.Agrees l (atLevel i) (atLevel j)

/-- Lemma 3.1. The argument works for arbitrarily long well-ordered
systems. The marks can have a non-dense image. -/
theorem coherent_tower [WellFoundedLT I] : Nonempty M.Tower := by
  obtain ⟨S,mx⟩ := M.maximal
  let missing := {i | ¬ ∃ g : M.MapAt i, (⟨i,g⟩ : M.Entry) ∈ S}
  have all (i : I) : ∃ g : M.MapAt i, (⟨i,g⟩ : M.Entry) ∈ S := by
    by_contra bad
    obtain ⟨j,hj,least⟩ := wellFounded_lt.has_min missing ⟨i,bad⟩
    have earlier (x : M.Entry) (hx : x ∈ S) : x.1 < j := by
      rcases lt_trichotomy x.1 j with l|e|l
      · exact l
      · rcases x with ⟨k,g⟩
        change k = j at e
        subst k
        exact (hj ⟨g,hx⟩).elim
      exact (hj (mx.prop.2 x hx _ l)).elim
    obtain ⟨g,hg⟩ := M.add_stage mx.prop.1 j
    let w : M.Entry := ⟨j,g⟩
    have coh : M.Coherent (insert w S) := by
      rintro x (rfl|hx) y (rfl|hy) l
      · exact M.agrees_refl _
      · exact ((earlier _ hy).not_ge l).elim
      · exact hg _ hx l
      exact mx.prop.1 _ hx _ hy l
    have init : M.Initial (insert w S) := by
      rintro x (rfl|hx) k l
      · obtain ⟨f,hf⟩ := not_not.mp (show k ∉ missing from fun h => least k h l)
        exact ⟨f,Or.inr hf⟩
      obtain ⟨f,hf⟩ := mx.prop.2 _ hx k l
      exact ⟨f,Or.inr hf⟩
    have e := mx.eq_of_le ⟨coh,init⟩ (subset_insert w S)
    exact hj ⟨g,e.symm.subset (mem_insert _ _)⟩
  choose F hF using all
  exact ⟨⟨F,fun l => mx.prop.1 _ (hF _) _ (hF _) l⟩⟩

namespace Tower
variable {M} (T : M.Tower) {i j : I}

abbrev π (i : I) := (T.atLevel i).hom

theorem tag (p : A.P i) : cone p ≤ T.π i (cone (M.mark p)) := (T.atLevel i).tag p

theorem incl (l : i ≤ j) (b : B.BA i) :
    T.π j (B.incl l b) = A.incl l (T.π i b) := T.coherent l b

theorem proj (l : i ≤ j) (b : B.BA j) :
    project (A.incl l) (T.π j b) ≤ T.π i (project (B.incl l) b) := by
  rw [project_le,← T.incl]
  exact OrderHomClass.mono _ (le_map_project _ _)

theorem project_tag (l : i ≤ j) {p : A.P j} {b : B.BA j}
    (h : cone p ≤ T.π j b) :
    cone (A.cut l p) ≤ T.π i (project (B.incl l) b) := by
  rw [← A.pr_cone,project_le,← T.incl]
  exact h.trans (OrderHomClass.mono _ (le_map_project _ _))

/-- When the starting mark is a projection, its map is uniquely
determined. In particular the two identical base orders give identity. -/
theorem base_map (pr : IsProjection (M.mark (i := i))) (b : B.BA i) :
    T.π i b = pr.embed b := by
  have low (v : B.BA i) : pr.embed v ≤ T.π i v :=
    order_on_cones fun p hp => (T.tag p).trans (OrderHomClass.mono _ (pr.cone_embed.mp hp))
  refine le_antisymm ?_ (low b)
  have h := low bᶜ
  rw [map_compl',map_compl',compl_le_compl_iff_le] at h
  exact h

theorem base_test (pr : IsProjection (M.mark (i := i))) {p : A.P i} {b : B.BA i} :
    cone p ≤ T.π i b ↔ cone (M.mark p) ≤ b := by
  rw [T.base_map pr]
  exact pr.cone_embed

end Tower
end
end InfinitaryCombinatorics.Formalizations.CHBracket.Marks
