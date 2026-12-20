import InfinitaryCombinatorics.InnerModel.PresentedSets
import InfinitaryCombinatorics.Invariants.Classical
import YesMetaZFC.SetTheory.Combinatorics.Dominating

/-! # Baire space and its two minima in the full universe

The converse directions recover arbitrary internal families of
functions before taking their cardinalities. No countability condition
is imposed on these families.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open YesMetaZFC.SetTheory.Combinatorics Invariants

abbrev realCode := natPresentation.mapCode natPresentation
variable {N : V.{0}.Domain} (sp : V.IsFunctionSpace (pairs zf) N naturals naturals)

abbrev baire := natPresentation.maps natPresentation sp

theorem eventual_iff (f g : ℕ → ℕ) :
    Ev_le_d (pairs zf) naturals (realCode f) (realCode g) ↔ EventuallyLE f g := by
  constructor
  · rintro ⟨x, m, late⟩
    obtain ⟨k, rfl⟩ := (natPresentation.mem _).mp m
    refine ⟨k, fun n kn => ?_⟩
    rcases late _ (natPresentation.point n) (fun e => kn.not_gt (nat_lt.mp e)) _ _
      (natPresentation.mapEntry natPresentation f n)
      (natPresentation.mapEntry natPresentation g n) with lt | e
    · exact (nat_lt.mp lt).le
    exact (natPresentation.inj e).le
  rintro ⟨k, late⟩
  refine ⟨_, natPresentation.point k, ?_⟩
  intro x m ge a b xa xb
  obtain ⟨n, rfl⟩ := (natPresentation.mem _).mp m
  rw [natPresentation.value natPresentation xa, natPresentation.value natPresentation xb]
  exact (late n (le_of_not_gt fun lt => ge (nat_lt.mpr lt))).lt_or_eq.imp
    nat_lt.mpr (congrArg natPresentation.code)

theorem bounded_iff (S : Set (ℕ → ℕ)) :
    Ev_bound_d (pairs zf) naturals N ((baire sp).ofSet S) ↔
      ∃ g, ∀ f ∈ S, EventuallyLE f g := by
  constructor
  · rintro ⟨y, m, h⟩
    obtain ⟨g, rfl⟩ := ((baire sp).mem _).mp m
    exact ⟨g, fun f hf => (eventual_iff f g).mp (h _ (((baire sp).belongs S f).mpr hf))⟩
  rintro ⟨g, h⟩
  refine ⟨_, (baire sp).point g, ?_⟩
  intro x m
  obtain ⟨f, hf, rfl⟩ := ((baire sp).inSet _ _).mp m
  exact (eventual_iff _ _).mpr (h f hf)

theorem dominating_iff (S : Set (ℕ → ℕ)) :
    Ev_dom_d (pairs zf) naturals N ((baire sp).ofSet S) ↔ Dominating S := by
  constructor
  · intro h f
    obtain ⟨y, m, le⟩ := h.2 _ ((baire sp).point f)
    obtain ⟨g, hg, rfl⟩ := ((baire sp).inSet _ _).mp m
    exact ⟨g, hg, (eventual_iff _ _).mp le⟩
  intro h
  refine ⟨(baire sp).contained _, ?_⟩
  intro x m
  obtain ⟨f, rfl⟩ := ((baire sp).mem _).mp m
  obtain ⟨g, hg, le⟩ := h f
  exact ⟨_, ((baire sp).belongs S g).mpr hg, (eventual_iff _ _).mpr le⟩

include sp in
theorem unbounded_size_iff (κ : Cardinal.{0}) :
    Ev_unbound_size_d (pairs zf) naturals N (ordinals.val κ.ord) ↔ boundingNumber ≤ κ := by
  constructor
  · rintro ⟨X, sub, unbound, size⟩
    obtain ⟨S, rfl⟩ := (baire sp).readSet sub
    have lo : boundingNumber ≤ #S :=
      csInf_le' ⟨S, fun h => unbound ((bounded_iff sp _).mpr h), rfl⟩
    exact lo.trans ((((baire sp).elements S).bound_iff κ).mp size)
  intro h
  obtain ⟨S, unb, e⟩ := (show boundingNumber ∈ unboundedCardinals from csInf_mem unboundedCardinals_nonempty)
  exact ⟨_, (baire sp).contained S, fun ok => unb ((bounded_iff sp _).mp ok),
    (((baire sp).elements S).bound_iff κ).mpr (e.trans_le h)⟩

include sp in
theorem dominating_size_iff (κ : Cardinal.{0}) :
    Ev_dom_size_d (pairs zf) naturals N (ordinals.val κ.ord) ↔ dominatingNumber ≤ κ := by
  constructor
  · rintro ⟨X, dom, size⟩
    obtain ⟨S, rfl⟩ := (baire sp).readSet dom.1
    exact (minimumSize_le ((dominating_iff sp S).mp dom)).trans
      ((((baire sp).elements S).bound_iff κ).mp size)
  intro h
  obtain ⟨S, dom, e⟩ := exists_minimum_dominating
  exact ⟨_, (dominating_iff sp S).mpr dom,
    (((baire sp).elements S).bound_iff κ).mpr (e.trans_le h)⟩

include sp in
theorem bounding_read {b} (bc : V.IsCardinal (pairs zf) b) (hb : Ev_b_d (pairs zf) naturals N b) :
    b = ordinals.val boundingNumber.ord := by
  obtain ⟨κ, rfl⟩ := initial bc
  have h := (unbounded_size_iff sp κ).mp hb.1
  rcases h.eq_or_lt with rfl | lt
  · rfl
  exact (hb.2 _ (ordinals.into (ord_lt_ord.mpr lt))
    ((unbounded_size_iff sp _).mpr le_rfl)).elim

include sp in
theorem dominating_read {d} (dc : V.IsCardinal (pairs zf) d) (hd : Ev_d_d (pairs zf) naturals N d) :
    d = ordinals.val dominatingNumber.ord := by
  obtain ⟨κ, rfl⟩ := initial dc
  have h := (dominating_size_iff sp κ).mp hd.1
  rcases h.eq_or_lt with rfl | lt
  · rfl
  exact (hd.2 _ (ordinals.into (ord_lt_ord.mpr lt))
    ((dominating_size_iff sp _).mpr le_rfl)).elim

include sp in
theorem bounding_realized :
    Ev_b_d (pairs zf) naturals N (ordinals.val boundingNumber.ord) := by
  obtain ⟨b, bc, hb⟩ := ev_b_exists_l (pairs zf) sg_project_zfc ordinals.omega sp
  rwa [bounding_read sp bc hb] at hb

include sp in
theorem dominating_realized :
    Ev_d_d (pairs zf) naturals N (ordinals.val dominatingNumber.ord) := by
  obtain ⟨d, dc, hd⟩ := ev_d_exists_l (pairs zf) sg_project_zfc ordinals.omega sp
  rwa [dominating_read sp dc hd] at hd

end InfinitaryCombinatorics.DoddJensen
