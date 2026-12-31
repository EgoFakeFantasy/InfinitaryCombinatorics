import Formalizations.CHBracket.QuotientRectangle

/-!
# Simultaneous root comparison for rectangles

Take entire ground sets of candidates in each factor. If every
surviving pair passes the quotient test, one root condition gives the
comparison in the original Boolean algebra for every pair at once.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable {X Y U V g : S.Domain}

def Rectangle (T : Lifted S κ w) (X Y d : S.Domain) :=
  ∃ r s, KPair_d S d r s ∧ (∃ x, S.mem x X ∧ T.first.Has x ∧ T.first.Le r x) ∧
    ∃ y, S.mem y Y ∧ T.first.Has y ∧ T.first.Le s y

theorem rectangle (X Y : S.Domain) :
    ∃ W, C.source.Lower W ∧ ∀ d, S.mem d W ↔ S.mem d C.D ∧ Rectangle T X Y d := by
  have Z := T.W.zf
  let D := C.D
  let B := T.first.B
  let R := T.first.R
  obtainₛ W, t := ⟪d ∈ D | ∃ r s, kpair0_sat_l(d,r,s) ∧
    (∃ x ∈ X, x ∈ B ∧ rd_entry0_sat_l(r,x,R)) ∧ ∃ y ∈ Y, y ∈ B ∧ rd_entry0_sat_l(s,y,R)⟫
  refine ⟨W,⟨fun _ h => ((t _).mp h).1,?_⟩,t⟩
  intro d m e k l
  obtain ⟨z,r,s,f,⟨x,hx,v,a⟩,y,hy,u,b⟩ := (t _).mp m
  obtain ⟨p,q,j,o⟩ := (C.car _).mp k
  have i := C.parts z f
  obtain ⟨pr,qs⟩ := (C.order k z j f).mp l
  exact (t _).mpr ⟨k,p,q,j,⟨x,hx,v,T.first.trans o.1 i.1 v pr a⟩,
    y,hy,u,T.first.trans o.2.1.1 i.2.1.1 u qs b⟩

namespace Roots
variable {C} (L : C.Roots) {G : S.Domain → Prop}
    (u : Generic_d S T.ground.B T.ground.R T.ground.B G)

def Rectangles (G : S.Domain → Prop) (X Y U : S.Domain) :=
  ∀ r s, S.mem r X → S.mem s Y → L.Tail G r → L.Tail G s → L.Below G r s U

include u

theorem test (o : C.source.Open U) :
    L.Rectangles G X Y U ↔
      ∃ g, G g ∧ ∀ d, S.mem d C.D → Rectangle T X Y d →
        BelowRoot_d (S := S) T.ground.R L.Y d g → S.mem d U := by
  obtain ⟨W,k,z⟩ := C.rectangle X Y
  constructor
  · intro h
    obtain ⟨b,l,f⟩ := C.source.lift_root L.two u k o (by
      intro d m v
      obtain ⟨_,r,s,p,⟨x,i,t,e⟩,y,j,w,g⟩ := (z _).mp m
      obtain ⟨a,b⟩ := L.components v p
      exact h x y i j (L.one.upward u a t e) (L.one.upward u b w g) d r s v p e g)
    exact ⟨b,l,fun d m v => f d ((z _).mpr ⟨m,v⟩)⟩
  rintro ⟨b,l,f⟩ x y i j r s d p q m n a e
  exact C.source.restrict_root L.two u l (fun d v => f _ ((z _).mp v).1 ((z _).mp v).2)
    k d ((z _).mpr ⟨L.two.has m,p,q,n,⟨x,i,L.one.has r,a⟩,y,j,L.one.has s,e⟩) m

theorem bound (o : C.source.Open U) (h : L.Rectangles G X Y U) :
    ∃ g, G g ∧ ∀ r s a b, S.mem r X → S.mem s Y → T.first.Has r → T.first.Has s →
      T.first.Cut κ r a → T.ground.Le a g → T.first.Meet s a b → T.first.Cut κ b a →
      ∃ d, S.mem d C.D ∧ KPair_d S d r b ∧ S.mem d U := by
  obtain ⟨g,m,f⟩ := (L.test u o).mp h
  refine ⟨g,m,?_⟩
  intro r s a b i j p q k t l c
  obtain ⟨d,n,v⟩ := C.pair (r := r) (s := b) ⟨p,T.first.total l.1,a,k.1.1,k,c⟩
  exact ⟨d,n,v,f _ n ⟨r,b,v,⟨r,i,p,T.first.refl p⟩,s,j,q,l.2.1⟩
    ⟨a,(L.pair _ _ _ _ n v).mpr ⟨k,c⟩,t⟩⟩

end Roots
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
