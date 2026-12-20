import InfinitaryCombinatorics.InnerModel.ReadLists

/-! # Ordinary star selection, in both directions

Use all lists to decode an internal selection. In the other direction
use the given internal support base, even when it omits most lists.
The support to cover is the countable union of finite rows from the
original open-cover theorem.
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
open YesMetaZFC.SetTheory.Ideal TBE TBE.PsiSpace TBE.PsiSpace.Stars

variable {A : Set (Set ℕ)} {D K N : V.{0}.Domain} (a : Presents A K)
  (pow : V.IsPowerSetOf D naturals) (sp : V.IsFunctionSpace (pairs zf) N naturals naturals)
  {t : V.{0}.Domain} {d : Test}

include a in
theorem allLists {L} (ab : A.Nonempty) (space : V.IsFunctionSpace (pairs zf) L naturals K) :
    SupportBase (pairs zf) naturals K naturals L := by
  obtain ⟨i, m⟩ := ab
  have point := a.point ⟨i, m⟩
  obtain ⟨p, fn, _⟩ := ZF.exists_constantFunction zf (pairs zf) (source := naturals) point
  refine ⟨⟨p, (space p).mpr fn, fun h => h⟩, fun f mf => (space f).mp mf, ?_⟩
  rintro _ Y yk ⟨j, inj⟩
  obtain ⟨f, hf, back⟩ := ZF.injection_retract_l (pairs zf) zf inj yk point
  refine ⟨f, (space f).mpr hf, hf, ?_⟩
  intro y m
  obtain ⟨n, nw, yn⟩ := inj.1.2.2 y m
  exact ⟨n, nw, back y n yn⟩

theorem list_for_table {P} (base : SupportBase (pairs zf) naturals K naturals P)
    (T : Table A) :
    ∃ p : ℕ → A, V.mem (natPresentation.mapCode a p) P ∧
      (⋃ n, (T n : Set A)) ⊆ range p := by
  let S := ⋃ n, (T n : Set A)
  have count : V.CardinalLessOrEqual (pairs zf) (a.ofSet S) naturals := by
    rw [(a.elements _).le_iff natPresentation, mk_nat]
    exact countable_rows T
  obtain ⟨L, lp, fn, cover⟩ := base.2.2 (KP.mem_irrefl_d (ZF.modelsKP zf) _) _
    (a.contained S) count
  obtain ⟨p, rfl⟩ := natPresentation.mapCode_read a fn
  refine ⟨p, lp, ?_⟩
  intro i m
  obtain ⟨x, _, e⟩ := cover _ ((a.belongs S i).mpr m)
  obtain ⟨n, _, eq⟩ := (natPresentation.readEntry a).mp e
  exact ⟨n, (a.inj eq).symm⟩

include sp in
theorem ordinary_read (ha : ADFamily A) (ab : A.Nonempty) (mode : Mode t d) :
    StarRows (pairs zf) naturals N K (adCode a pow) naturals t ↔ Ordinary d (PsiSpace A) := by
  rw [ordinary_iff_rows ha.1]
  constructor
  · intro h f
    obtain ⟨L, space⟩ := ZF.exists_functionSpace zf (pairs zf) naturals K
    obtain ⟨p, pl, g, gn, hit⟩ := h L (allLists a ab space) _ (a.mapFunction (baire sp) f)
    obtain ⟨q, rfl⟩ := natPresentation.mapCode_read a ((space _).mp pl)
    obtain ⟨u, rfl⟩ := ((baire sp).mem _).mp gn
    exact rows_of_widths ((successful_iff a pow sp f q u mode).mp hit)
  intro h P base F fn
  obtain ⟨f, rfl⟩ := a.mapCode_read (baire sp) fn
  obtain ⟨T, hit⟩ := h f
  obtain ⟨p, pp, sub⟩ := list_for_table a base T
  obtain ⟨g, ok⟩ := widths_of_rows sub hit
  exact ⟨_, pp, _, (baire sp).point g, (successful_iff a pow sp f p g mode).mpr ok⟩

end InfinitaryCombinatorics.DoddJensen
