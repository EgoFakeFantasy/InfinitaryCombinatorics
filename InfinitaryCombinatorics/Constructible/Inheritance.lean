import InfinitaryCombinatorics.Constructible.Transfer
import SquareInheritance

/-! # A second, external reading of the same constructible graph

For a fixed sequence the graph is uniquely determined on its limit
indices. Compare the two object predicates for the inner successor
and the constructible system directly with their native counterparts. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M}
variable {θ : Ordinal.{u}} {C : θ.ToType → Set θ.ToType}
variable {S F P T G Q : M.Domain}

theorem Graph.includes (g : E.Graph C S F P) (h : E.Graph C T G Q) : M.MemberSubset F G := by
  apply relation_subset E.zf (fn0_function_l (ZF.modelsKP E.zf) g.fn).1.1
  intro x B e
  have xs := (g.fn.bound_l e).1
  obtain ⟨i,rfl⟩ := E.points ((g.limits x).mp xs).1
  obtain ⟨A,a⟩ := h.get ((E.at_limit g.limits _).mp xs)
  have r := (g.read i B e).trans (h.read i A a).symm
  have eq : B = A := by
    apply E.zf.1.eq_of_same_members
    intro z
    constructor
    · intro m
      obtain ⟨y,rfl⟩ := E.points (g.sub e _ m)
      exact (Set.ext_iff.mp r y).mp m
    intro m
    obtain ⟨y,rfl⟩ := E.points (h.sub a _ m)
    exact (Set.ext_iff.mp r y).mpr m
  exact eq.symm ▸ a

theorem Graph.unique (g : E.Graph C S F P) (h : E.Graph C T G Q) : F = G :=
  E.zf.1.eq_of_same_members _ _ fun x => ⟨g.includes h x,h.includes g x⟩

end Ordinals

namespace Universe
variable {α θ : Ordinal.{u}} {κ : Cardinal.{u}}

theorem innerNext_iff_native (α θ : Ordinal.{u}) :
    InnerNext_d (ZF.modelsKP zf) (ordinals.val α) (ordinals.val θ) ↔ SuccessorInL α θ :=
  (Square.innerNext_iff zf (inner.val α) (inner.val θ)).trans (successor_iff α θ)

theorem innerSystem_iff_native (α θ : Ordinal.{u}) :
    InnerSystem_d (ordinals.val α) (ordinals.val θ) ↔ SquareInL α θ := by
  constructor
  · rintro ⟨S,l,F,h,s⟩
    obtain ⟨P,p,f,rows⟩ := s
    have g := ordinals.rows_graph l p f
    obtain ⟨_,_,r⟩ := sequence_graph (ordinals.rows θ F)
    exact ⟨_,(g.unique r) ▸ h,g.read_clubs ⟨P,p,f,rows⟩⟩
  rintro ⟨C,m,r⟩
  obtain ⟨S,P,g⟩ := sequence_graph C
  exact ⟨S,g.limits,_,m,g.write_clubs r⟩

/-- Evaluate the ambient formula or work entirely inside L. -/
theorem ambient_iff_inner (α θ : Ordinal.{u}) :
    InnerSystem_d (ordinals.val α) (ordinals.val θ) ↔
      Holds (inner.val α) (inner.val θ) :=
  (innerSystem_iff_native α θ).trans (inner_holds_iff α θ).symm

theorem size_iff (α θ : Ordinal.{u}) :
    V.Equinumerous (pairs zf) (ordinals.val α) (ordinals.val θ) ↔ α.card = θ.card := by
  constructor
  · intro h
    have b := h.symm zf (pairs zf)
    obtain ⟨f,i,_⟩ := h
    obtain ⟨g,j,_⟩ := b
    exact (card_le_iff.mp ⟨f,i⟩).antisymm (card_le_iff.mp ⟨g,j⟩)
  intro e
  exact ZF.equinumerous_of_cardinalLessOrEqual zf (pairs zf) (card_le_iff.mpr e.le)
    (card_le_iff.mpr e.ge)

theorem hartogs_ordinal (α : Ordinal.{u}) :
    V.IsHartogsNumber (pairs zf) (ordinals.val (Order.succ α.card).ord) (ordinals.val α) := by
  refine ⟨ordinals.ordinal _,?_⟩
  intro x o
  obtain ⟨β,rfl⟩ := all_ordinals o
  rw [ordinals.lt,card_le_iff,lt_ord,Order.lt_succ_iff]

/-- Read the two universal quantifiers, including for finite bounds. -/
theorem for_ordinals_iff (P : V.{u}.Domain → V.{u}.Domain → Prop) :
    (∀ k t, V.IsOrdinal k → V.IsHartogsNumber (pairs zf) t k → P k t) ↔
    ∀ α : Ordinal.{u}, P (ordinals.val α) (ordinals.val (Order.succ α.card).ord) := by
  constructor
  · exact fun h α => h _ _ (ordinals.ordinal α) (hartogs_ordinal α)
  intro k a b o t
  obtain ⟨α,rfl⟩ := all_ordinals o
  exact (unique_hartogs t (hartogs_ordinal α)).symm ▸ k α

theorem ordinal_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL ordinalStatement) ↔
      ∀ α θ : Ordinal.{u}, SuccessorInL α θ → SquareInL α θ := by
  rw [relativized_iff,Square.ordinal_iff innerZF]
  constructor
  · exact fun h a t m => (inner_holds_iff _ _).mp (h _ _ (inner.ordinal a)
      ((successor_iff a t).mpr m))
  intro h k t o s
  obtain ⟨a,rfl⟩ := inner_ordinals o
  obtain ⟨b,rfl⟩ := inner_ordinals s.1
  exact (inner_holds_iff a b).mpr (h a b ((successor_iff _ _).mp s))

theorem short_in_L (h : SuccessorInL α θ) : SquareInL α θ :=
  ordinal_in_L_iff.mp (FirstOrderSemantics.sound_l zf ordinal_in_L_derives) α θ h

def Outcome (α : Ordinal.{u}) : Prop :=
  ∃ δ : Ordinal.{u}, α < δ ∧ SuccessorInL α δ ∧ SquareInL α δ ∧
    (δ = (Order.succ α.card).ord ∨ (δ < (Order.succ α.card).ord ∧ δ.card = α.card ∧
      ∀ f : δ.ToType ↪ α.ToType, ¬ L_d (M := V) (injection f)))

theorem outcome_iff_native (α : Ordinal.{u}) :
    Outcome_d (ZF.modelsKP zf) (ordinals.val α) (ordinals.val (Order.succ α.card).ord) ↔
      Outcome α := by
  constructor
  · rintro ⟨d,m,n,g,p⟩
    obtain ⟨δ,rfl⟩ := all_ordinals n.1
    have h := (innerNext_iff_native _ _).mp n
    refine ⟨δ,ordinals.lt.mp m,h,(innerSystem_iff_native _ _).mp g,?_⟩
    rcases p with e|⟨l,b,_⟩
    · exact .inl (ordinals.injective e)
    exact .inr ⟨ordinals.lt.mp l,(size_iff _ _).mp b,h.no_collapse⟩
  rintro ⟨δ,m,n,g,p⟩
  have h := (innerNext_iff_native _ _).mpr n
  refine ⟨_,ordinals.into m,h,(innerSystem_iff_native _ _).mpr g,?_⟩
  rcases p with e|⟨l,b,_⟩
  · exact .inl (congrArg ordinals.val e)
  exact .inr ⟨ordinals.into l,(size_iff _ _).mpr b,
    InnerNext_d.no_injection zf h⟩

theorem outcomeStatement_iff :
    V.{u}.SatisfiesSentence outcomeStatement ↔ ∀ α : Ordinal.{u}, Outcome α := by
  rw [Square.outcome_iff zf,for_ordinals_iff]
  simp only [outcome_iff_native]

theorem agreement_iff_native :
    V.{u}.SatisfiesSentence agreement ↔ ∀ α : Ordinal.{u},
      SuccessorInL α (Order.succ α.card).ord →
        ∃ C : (Order.succ α.card).ord.ToType → Set (Order.succ α.card).ord.ToType,
          ShortClubs α C := by
  rw [Square.agreement_iff zf,for_ordinals_iff]
  simp only [innerNext_iff_native,holds_iff]

theorem successor_alternatives (α : Ordinal.{u}) : Outcome α :=
  outcomeStatement_iff.mp (FirstOrderSemantics.sound_l zf outcome_derives) α

theorem square_for_every_cardinal (κ : Cardinal.{u}) :
    ∃ θ : Ordinal.{u}, κ.ord < θ ∧ θ ≤ (Order.succ κ).ord ∧
      SuccessorInL κ.ord θ ∧ SquareInL κ.ord θ := by
  obtain ⟨t,l,n,s,_⟩ := successor_alternatives κ.ord
  exact ⟨t,l,n.le,n,s⟩

end Universe

end InfinitaryCombinatorics.Constructible
