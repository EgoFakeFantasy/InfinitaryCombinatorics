import InfinitaryCombinatorics.InnerModel.ReadBaire
import InfinitaryCombinatorics.InnerModel.StarTests
import InfinitaryCombinatorics.MAD.PsiStarLists

/-! # Reading indexed AD families

A code for an indexed family is injective because no infinite row
can be almost disjoint from itself. This lets the presentation use
the actual members of the family as indices without duplicates.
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

theorem finite_naturals (S : Set ℕ) :
    Finite_d (pairs zf) naturals (natPresentation.ofSet S) ↔ S.Finite := by
  rw [fe_fin_iff_bound_l (pairs zf) zf ordinals.omega (natPresentation.contained S)]
  constructor
  · rintro ⟨m, mw, sub⟩
    obtain ⟨n, rfl⟩ := (natPresentation.mem _).mp mw
    exact (finite_Iio n).subset (fun x hx => nat_lt.mp
      (sub _ ((natPresentation.belongs _ _).mpr hx)))
  intro h
  obtain ⟨n, hn⟩ := h.bddAbove
  refine ⟨_, natPresentation.point (n+1), ?_⟩
  intro x m
  obtain ⟨i, hi, rfl⟩ := (natPresentation.inSet S x).mp m
  exact nat_lt.mpr (Nat.lt_succ_of_le (hn hi))

theorem orthogonal_iff (S T : Set ℕ) :
    Fe_orth_d (pairs zf) naturals (natPresentation.ofSet S) (natPresentation.ofSet T) ↔
      (S ∩ T).Finite := by
  rw [← finite_naturals]
  apply fe_orth_iff_inter_l _ zf
  intro x
  constructor
  · intro m
    obtain ⟨i, hi, rfl⟩ := (natPresentation.inSet _ _).mp m
    exact ⟨(natPresentation.belongs _ _).mpr hi.1, (natPresentation.belongs _ _).mpr hi.2⟩
  rintro ⟨xs, xt⟩
  obtain ⟨i, si, rfl⟩ := (natPresentation.inSet _ _).mp xs
  exact (natPresentation.belongs _ _).mpr ⟨si, (natPresentation.belongs _ _).mp xt⟩

variable {A : Set (Set ℕ)} {D K R : V.{0}.Domain}
  (a : Presents A K) (pow : V.IsPowerSetOf D naturals)

abbrev adCode := a.mapCode (natPresentation.subsets pow) Subtype.val

theorem ad_iff : AdSeq (pairs zf) naturals D K (adCode a pow) ↔ ADFamily A := by
  constructor
  · intro ad
    have e i := a.mapEntry (natPresentation.subsets pow) (fun j : A => j.val) i
    refine ⟨fun X m => ?_, fun X mx Y my ne => ?_⟩
    · exact fun fin => (ad.2.1 _ _ (e ⟨X, m⟩)).2 ((finite_naturals X).mpr fin)
    · exact (orthogonal_iff X Y).mp (ad.2.2 _ _ _ _ (e ⟨X, mx⟩) (e ⟨Y, my⟩)
        (fun eq => ne (congrArg Subtype.val (a.inj eq))))
  intro ad
  refine ⟨a.mapFunction (natPresentation.subsets pow) Subtype.val, ?_, ?_⟩
  · intro i X ix
    obtain ⟨j, rfl, rfl⟩ := (a.readEntry (natPresentation.subsets pow)).mp ix
    exact ⟨natPresentation.contained _, fun fin => ad.1 _ j.property ((finite_naturals _).mp fin)⟩
  intro i j X Y ix jy ne
  obtain ⟨x, rfl, rfl⟩ := (a.readEntry (natPresentation.subsets pow)).mp ix
  obtain ⟨y, rfl, rfl⟩ := (a.readEntry (natPresentation.subsets pow)).mp jy
  exact (orthogonal_iff _ _).mpr (ad.2 _ x.property _ y.property
    (fun eq => ne (congrArg _ (Subtype.ext eq))))

def Presents.reindex {X Y : Type} (a : Presents X K) (e : X ≃ Y) : Presents Y K where
  code y := a.code (e.symm y)
  inj := a.inj.comp e.symm.injective
  mem z := by
    rw [a.mem]
    exact ⟨fun ⟨i, m⟩ => ⟨e i, by simpa using m⟩, fun ⟨j, m⟩ => ⟨e.symm j, m⟩⟩

theorem ad_read {κ : Cardinal.{0}} (ad : AdSeq (pairs zf) naturals D (ordinals.val κ.ord) R) :
    ∃ (A : Set (Set ℕ)) (a : Presents A (ordinals.val κ.ord)),
      #A = κ ∧ R = adCode a pow ∧ ADFamily A := by
  let x := Presents.ordinal κ.ord
  let y := natPresentation.subsets pow
  obtain ⟨r, rfl⟩ := x.mapCode_read y ad.1
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    have ox := ad.2.2 _ _ _ _ (x.mapEntry y r i) (x.mapEntry y r j)
      (fun e => ne (x.inj e))
    have fin := (orthogonal_iff (r i) (r j)).mp ox
    rw [eq, inter_self] at fin
    exact (ad.2.1 _ _ (x.mapEntry y r j)).2 ((finite_naturals _).mpr fin)
  let e := Equiv.ofInjective r inj
  let a := x.reindex e
  have he : x.mapCode y r = adCode a pow := by
    apply (x.mapFunction y r).1.1.eq_of_pairMember_iff zf.1 (a.mapFunction y Subtype.val).1.1
    intro i X
    constructor
    · intro m
      obtain ⟨j, rfl, rfl⟩ := (x.readEntry y).mp m
      refine (a.readEntry y).mpr ⟨e j, ?_, rfl⟩
      change x.code j = x.code (e.symm (e j))
      rw [e.symm_apply_apply]
    intro m
    obtain ⟨j, rfl, rfl⟩ := (a.readEntry y).mp m
    exact (x.readEntry y).mpr ⟨e.symm j, rfl,
      congrArg (fun z : range r => y.code z.val) (e.apply_symm_apply j).symm⟩
  refine ⟨range r, a, (mk_range_eq r inj).trans (mk_ord_toType _), he,
    (ad_iff a pow).mp ?_⟩
  rw [← he]
  exact ad

end InfinitaryCombinatorics.DoddJensen
