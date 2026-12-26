import InfinitaryCombinatorics.InnerModel.Lists.CoreWeak
import InfinitaryCombinatorics.InnerModel.Lists.WeakNative
import InfinitaryCombinatorics.InnerModel.NativeCoreSquare

/-! # Reading weak square in the core, including collapsed ordinals

At an arbitrary height retain each width injection as a graph in the
core. When the height is the common Hartogs number, an external width
bound already suffices by the size comparison theorem.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
open YesMetaZFC.SetTheory.Ideal
universe u

def FamiliesInCore (α : Ordinal.{u}) {θ : Ordinal.{u}}
    (D : θ.ToType → Set (Set θ.ToType)) : Prop :=
  InCore (familySequence D) ∧ CoherentFamilies α D ∧
    ∀ x ∈ StrictLimitPoints univ, (familyPresentation (D x)).EmbedsInCore (Presents.ordinal α)

def WeakInCore (α θ : Ordinal.{u}) : Prop :=
  ∃ D : θ.ToType → Set (Set θ.ToType), FamiliesInCore α D

def CoreSingularWeakSquares : Prop :=
  ∀ α θ : Ordinal.{u}, SingularInCore α → SuccessorInCore α θ → WeakInCore α θ

def SingularCoreWeakSquares : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → WeakInCore κ.ord (Order.succ κ).ord

def SingularWeakSquares : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → WeakSquare κ

variable {α θ : Ordinal.{u}} {F : V.{u}.Domain} {κ : Cardinal.{u}}

theorem coreWeakAt_native_iff :
    CoreWeakAt zf (ordinals.val omega0) (ordinals.val α) (ordinals.val θ) F ↔
      ∃ D : θ.ToType → Set (Set θ.ToType), F = familySequence D ∧ FamiliesInCore α D := by
  constructor
  · rintro ⟨hf,h,bd⟩
    obtain ⟨D,rfl,cl,_⟩ := weakGraphOrdinal_iff.mp h
    exact ⟨D,rfl,hf,cl,fun x hx =>
      ((familyPresentation (D x)).coreSmall_iff (Presents.ordinal α)).mp
        (bd _ _ (familySequence_entry D x hx))⟩
  · rintro ⟨D,rfl,hf,cl,width⟩
    refine ⟨hf,weakGraphOrdinal_iff.mpr ⟨D,rfl,cl,?_⟩,?_⟩
    · intro x hx
      obtain ⟨_,j,_⟩ := width x hx
      exact ⟨j⟩
    · intro a B entry'
      obtain ⟨x,rfl,rfl⟩ := (entry (fun t : Universe.Limits θ => ordinals.point t.val)
        (fun t => family (D t.val)) _ _).mp entry'
      exact ((familyPresentation _).coreSmall_iff (Presents.ordinal α)).mpr (width _ x.property)

theorem weakInCore_iff :
    WeakAt Core.zfCore (Core.val α) (Core.val θ) ↔ WeakInCore α θ := by
  constructor
  · rintro ⟨S,lim,f,h⟩
    have read := (coreWeakAt_iff zf ordinals.omega (F := f.val)
      (Core.ordinal α) (Core.ordinal θ)).mpr ⟨f,rfl,S,lim,h⟩
    obtain ⟨D,_,sys⟩ := coreWeakAt_native_iff.mp read
    exact ⟨D,sys⟩
  · rintro ⟨D,sys⟩
    have read := (coreWeakAt_native_iff (F := familySequence D)).mpr ⟨D,rfl,sys⟩
    obtain ⟨f,_,S,lim,h⟩ := (coreWeakAt_iff zf ordinals.omega
      (Core.ordinal α) (Core.ordinal θ)).mp read
    exact ⟨S,lim,f,h⟩

theorem weakInCore_of_correct (next : SuccessorInCore κ.ord (Order.succ κ).ord) :
    WeakInCore κ.ord (Order.succ κ).ord ↔
      ∃ D : (Order.succ κ).ord.ToType → Set (Set (Order.succ κ).ord.ToType),
        InCore (familySequence D) ∧ SquareSystem κ D ∧
        ∀ x ∈ StrictLimitPoints univ, #(D x) ≤ κ := by
  have im := dj_core_inner_l zf.{u} (ordinals.val omega0)
  have cm := dj_core_zfc_l sg_project_zfc.{u} ordinals.omega
  have cmp (F : Core.Model.{u}.Domain) := weakGraph_iff_image Core.zfCore zf Subtype.val
    im.inj im.full (F := F) cm (Core.ordinal κ.ord) (Core.successor_iff.mpr next) (hartogs κ)
  rw [← weakInCore_iff]
  constructor
  · rintro ⟨S,lim,F,fam⟩
    obtain ⟨D,h,sq,bd⟩ := weakGraph_iff.mp ((cmp F).mp ⟨S,lim,fam⟩)
    exact ⟨D,h ▸ (show InCore F.val from F.property),sq,bd⟩
  · rintro ⟨D,h,sq,bd⟩
    let F : Core.Model.{u}.Domain := ⟨familySequence D,h⟩
    obtain ⟨S,lim,fam⟩ := (cmp F).mpr (weakGraph_iff.mpr ⟨D,rfl,sq,bd⟩)
    exact ⟨S,lim,F,fam⟩

theorem inK_singularWeakSquares_iff :
    V.{u}.SatisfiesSentence (inK singularWeakSquares) ↔ CoreSingularWeakSquares.{u} := by
  rw [inK_iff zf ordinals.omega,singularWeakSquares_iff Core.zfCore]
  constructor
  · intro h α θ sing next
    exact weakInCore_iff.mp (h _ _ (Core.singular_iff.mpr sing) (Core.successor_iff.mpr next))
  · intro h a t sing next
    obtain ⟨α,rfl⟩ := Core.all sing.1.1
    obtain ⟨θ,rfl⟩ := Core.all next.1
    exact weakInCore_iff.mpr (h _ _ (Core.singular_iff.mp sing) (Core.successor_iff.mp next))

theorem singularCoreWeakSquares_native_iff :
    V.{u}.SatisfiesSentence singularCoreWeakSquares ↔ SingularCoreWeakSquares.{u} := by
  rw [singularCoreWeakSquares_iff zf]
  constructor
  · intro h κ sing
    obtain ⟨_,graph⟩ := h _ _ _ ordinals.omega (native_singular_iff.mpr sing) (hartogs κ)
    obtain ⟨D,_,sys⟩ := coreWeakAt_native_iff.mp graph
    exact ⟨D,sys⟩
  · intro h w a t hw sing next
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ,rfl⟩ := initial sing.1
    rw [unique_hartogs next (hartogs κ)]
    obtain ⟨D,sys⟩ := h κ (native_singular_iff.mp sing)
    exact ⟨_,coreWeakAt_native_iff.mpr ⟨D,rfl,sys⟩⟩

theorem singularWeakSquares_native_iff :
    V.{u}.SatisfiesSentence singularWeakSquares ↔ SingularWeakSquares.{u} := by
  rw [singularWeakSquares_iff zf]
  constructor
  · intro h κ sing
    exact weakAt_iff.mp (h _ _ (native_singular_iff.mpr sing) (hartogs κ))
  · intro h a t sing next
    obtain ⟨κ,rfl⟩ := initial sing.1
    rw [unique_hartogs next (hartogs κ)]
    exact weakAt_iff.mpr (h κ (native_singular_iff.mp sing))

theorem singularCoreWeakSquares_transfer (no : ¬ HasInnerMeasurable.{u})
    (internal : CoreSingularWeakSquares.{u}) : SingularCoreWeakSquares.{u} :=
  singularCoreWeakSquares_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l (nativeModels no) singularCoreWeakSquares_derives)
    (inK_singularWeakSquares_iff.mpr internal))

theorem singularWeakSquares_transfer (no : ¬ HasInnerMeasurable.{u})
    (internal : CoreSingularWeakSquares.{u}) : SingularWeakSquares.{u} :=
  singularWeakSquares_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l (nativeModels no) singularWeakSquares_transfer_derives)
    (inK_singularWeakSquares_iff.mpr internal))

end InfinitaryCombinatorics.DoddJensen.Guessing
