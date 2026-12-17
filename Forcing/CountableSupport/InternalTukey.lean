import CofinalBounds

/-! Galois–Tukey maps in arbitrary models of ZFC. Restriction and
range take the image of the entire internal family. No enumeration
of its members by external names is required. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


/-- A semantic reading of a pair of object predicates and their
relation. Both sides live in one structure. -/
structure InternalRelation (M : Structure.{u}) where
  left : M.Domain → Prop
  right : M.Domain → Prop
  holds : M.Domain → M.Domain → Prop

namespace InternalRelation
variable {I : kpair_convention_l.Interpretation M} {S T : InternalRelation M} {μ κ : M.Domain}

def dual (S : InternalRelation M) : InternalRelation M :=
  ⟨S.right,S.left,fun y x => ¬ S.holds x y⟩

def Covers (S : InternalRelation M) (A : M.Domain) : Prop :=
  (∀ y, M.mem y A → S.right y) ∧ ∀ x, S.left x → ∃ y, M.mem y A ∧ S.holds x y

def Upper (S : InternalRelation M) (I : kpair_convention_l.Interpretation M) (μ : M.Domain) : Prop :=
  ∃ A, M.CardinalLessOrEqual I A μ ∧ S.Covers A

def Below (S : InternalRelation M) (I : kpair_convention_l.Interpretation M) (μ : M.Domain) : Prop :=
  ∀ A, M.CardinalLessOrEqual I A μ → (∀ y, M.mem y A → S.right y) →
    ∃ x, S.left x ∧ ∀ y, M.mem y A → ¬ S.holds x y

def Minimum (S : InternalRelation M) (I : kpair_convention_l.Interpretation M) (κ : M.Domain) : Prop :=
  M.IsCardinal I κ ∧ S.Upper I κ ∧ ∀ μ, M.mem μ κ → S.Below I μ

/-- The graph is an actual set of ordered pairs in the model. Allow
a larger ambient domain and codomain for convenient uniformization. -/
def Maps (I : kpair_convention_l.Interpretation M) (P Q : M.Domain → Prop) (f : M.Domain) : Prop :=
  (∃ D E, M.IsSetFunctionFromTo I f D E) ∧
    ∀ x, P x → ∃ y, Q y ∧ M.PairMember I x y f

def Reduces (S T : InternalRelation M) (I : kpair_convention_l.Interpretation M) : Prop :=
  ∃ f g, Maps I S.left T.left f ∧ Maps I T.right S.right g ∧
    ∀ x u y v, S.left x → T.right y → M.PairMember I x u f → M.PairMember I y v g →
      T.holds u y → S.holds x v

theorem Reduces.dual (m : S.Reduces T I) : T.dual.Reduces S.dual I := by
  obtain ⟨f,g,hf,hg,law⟩ := m
  exact ⟨g,f,hg,hf,fun y v x u hy hx yv xu no hit => no (law x u y v hx hy xu yv hit)⟩

theoremₛ Maps.image {P Q : M.Domain → Prop} {f X : M.Domain}
    (map : Maps pairs P Q f) (ord : M.IsOrdinal μ) (size : M.CardinalLessOrEqual pairs X μ)
    (good : ∀ x, M.mem x X → P x) :
    ∃ Y, M.CardinalLessOrEqual pairs Y μ ∧ (∀ y, M.mem y Y → Q y) ∧
      ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ Entry_d M x y f := by
  obtain_dep ⟨⟨D,E,fn⟩,total⟩ := map
  obtain_dep ⟨g,rest⟩ := ZF.exists_restriction zf pairs f X
  have fg := rest.isSetFunctionFromTo fn (by
    intro x hx
    obtain_dep ⟨_,_,xy⟩ := total x (good x hx)
    exact fn.input_mem_of_pairMember xy)
  obtain_dep ⟨Y,ran⟩ := ZF.exists_range_of_setFunction zf pairs fg.1 fg.2.1
  have law y : M.mem y Y ↔ ∃ x, M.mem x X ∧ Entry_d M x y f := by
    rw [ran y]
    exact exists_congr fun x => rest.2 x y
  refine ⟨Y,small_range Z ord size fg.1 fg.2.1 ran,fun y hy => ?_,law⟩
  obtain_dep ⟨x,hx,xy⟩ := (law y).mp hy
  obtain_dep ⟨z,hz,xz⟩ := total x (good x hx)
  exact fn.1.2 x z y xz xy ▸ hz

theoremₛ Reduces.upper (m : S.Reduces T pairs) (ord : M.IsOrdinal μ) (h : T.Upper pairs μ) :
    S.Upper pairs μ := by
  obtain_dep ⟨_,_,f,g,law⟩ := m
  obtain_dep ⟨A,cap,good,hit⟩ := h
  obtain_dep ⟨B,size,ok,read⟩ := g.image Z ord cap good
  refine ⟨B,size,ok,fun x hx => ?_⟩
  obtain_dep ⟨u,hu,xu⟩ := f.2 x hx
  obtain_dep ⟨y,hy,uy⟩ := hit u hu
  obtain_dep ⟨v,_,yv⟩ := g.2 y (good y hy)
  exact ⟨v,(read v).mpr ⟨y,hy,yv⟩,law x u y v hx (good y hy) xu yv uy⟩

theoremₛ Reduces.below (m : S.Reduces T pairs) (ord : M.IsOrdinal μ) (h : S.Below pairs μ) :
    T.Below pairs μ := by
  obtain_dep ⟨_,_,f,g,law⟩ := m
  intro A cap good
  obtain_dep ⟨B,size,ok,read⟩ := g.image Z ord cap good
  obtain_dep ⟨x,hx,no⟩ := h B size ok
  obtain_dep ⟨u,hu,xu⟩ := f.2 x hx
  refine ⟨u,hu,fun y hy uy => ?_⟩
  obtain_dep ⟨v,_,yv⟩ := g.2 y (good y hy)
  exact no v ((read v).mpr ⟨y,hy,yv⟩) (law x u y v hx (good y hy) xu yv uy)

theoremₛ transfer (f : S.Reduces T pairs) (g : T.Reduces S pairs) (h : S.Minimum pairs κ) :
    T.Minimum pairs κ :=
  ⟨h.1,g.upper Z h.1.1 h.2.1,fun μ lt => f.below Z (h.1.1.mem lt) (h.2.2 μ lt)⟩

theoremₛ equivalent (f : S.Reduces T pairs) (g : T.Reduces S pairs) :
    S.Minimum pairs κ ↔ T.Minimum pairs κ :=
  ⟨transfer Z f g,transfer Z g f⟩

end InternalRelation

end InfinitaryCombinatorics.CountableSupport
