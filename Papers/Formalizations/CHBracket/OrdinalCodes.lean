import Formalizations.CHBracket.RelativeBound
import Formalizations.CHBracket.AlternatingRule

/-!
# Coding the iteration by ordinals

Conditions are identified exactly when they extend one another. Taking
principal downsets makes the identification independent of any choice of
representatives. No size estimate on the raw collection of names is used.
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

variable {κ X Y A B R C Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}

set_predicate Cone_d / cone_m (D V p Y) in S :=
  ⟪∀ x, x ∈ Y ↔ x ∈ D ∧ entry_sat_l(x,p,V)⟫

structure Numbering (I : kpair_convention_l.Interpretation S)
    (κ D V B F : S.Domain) : Prop where
  sub : S.MemberSubset B κ
  fn : S.IsSetFunctionFromTo I F D B
  onto : S.IsSetSurjectiveOnto I F D B
  same : ∀ {p q a b}, Entry_d S p a F → Entry_d S q b F →
    (a = b ↔ Entry_d S p q V ∧ Entry_d S q p V)

include Z

theoremₛ restrict_map (fn : S.IsSetFunctionFromTo pairs F D B) (inc : S.MemberSubset E D) :
    ∃ G, S.IsSetFunctionFromTo pairs G E B ∧ S.IsRestrictionOf pairs G F E := by
  obtain ⟨G,g⟩ := ZF.exists_restriction zf pairs F E
  refine ⟨G,⟨g.isSetFunction fn.1,g.isDomainOf fn.2.1 inc,fun p hp => ?_⟩,g⟩
  obtain ⟨a,t,u⟩ := fn.2.2 p (inc _ hp)
  exact ⟨a,t,(g.2 p a).mpr ⟨hp,u⟩⟩

theoremₛ number (ord : Cond_order_d S D V D) (inc : S.MemberSubset E D)
    (small : S.CardinalLessOrEqual pairs E κ)
    (reps : ∀ p, S.mem p D → ∃ q, S.mem q E ∧ Entry_d S p q V ∧ Entry_d S q p V) :
    ∃ B F, Numbering pairs κ D V B F := by
  obtainₛ Q, ran, G, fn, law := ⟪p ∈ D ↦ Y | cone_sat_l(D,V,p,Y)⟫ using pairs
  case total =>
    intro p _
    obtainₛ Y, y := ⟪x ∈ D | entry_sat_l(x,p,V)⟫
    exact ⟨Y,y⟩
  case unique =>
    intro p _ Y T y t
    exact Z.1.eq_of_same_members Y T (fun x => (y x).trans (t x).symm)
  have equiv {p q Y T} (py : Entry_d S p Y G) (qt : Entry_d S q T G) :
      Y = T ↔ Entry_d S p q V ∧ Entry_d S q p V := by
    obtain ⟨hp,y⟩ := (law p Y).mp py
    obtain ⟨hq,t⟩ := (law q T).mp qt
    constructor
    · rintro rfl
      exact ⟨((t p).mp ((y p).mpr ⟨hp,ord.refl p hp⟩)).2,
        ((y q).mp ((t q).mpr ⟨hq,ord.refl q hq⟩)).2⟩
    rintro ⟨pq,qp⟩
    apply Z.1.eq_of_same_members
    intro x
    rw [y x,t x]
    exact ⟨fun ⟨u,v⟩ => ⟨u,ord.trans _ _ _ u hp hq v pq⟩,
      fun ⟨u,v⟩ => ⟨u,ord.trans _ _ _ u hq hp v qp⟩⟩
  obtain ⟨H,h,res⟩ := restrict_map Z fn inc
  have onto : S.IsSetSurjectiveOnto pairs H E Q := by
    intro Y hy
    obtain ⟨p,hp,py⟩ := (ran Y).mp hy
    obtain ⟨q,hq,e⟩ := reps p hp
    obtain ⟨T,_,qt⟩ := fn.2.2 q (inc _ hq)
    have eq := (equiv ((law p Y).mpr ⟨hp,py⟩) qt).mpr e
    subst T
    exact ⟨q,hq,(res.2 q Y).mpr ⟨hq,qt⟩⟩
  obtain ⟨J,j,inj⟩ := le_comp zf (ZFC.surjection_bound_l pairs Z h onto) small
  obtainₛ B, t, F, g, e := ⟪p ∈ D ↦ a | ∃ Y, entry_sat_l(p,Y,G) ∧ entry_sat_l(Y,a,J)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨Y,u,v⟩ := fn.2.2 p hp
    obtain ⟨a,_,w⟩ := j.2.2 Y u
    exact ⟨a,Y,v,w⟩
  case unique =>
    rintro p _ a b ⟨Y,u,v⟩ ⟨T,r,s⟩
    have := fn.1.2 _ _ _ u r
    subst T
    exact j.1.2 _ _ _ v s
  refine ⟨B,F,?_,g,?_,?_⟩
  · intro a ha
    obtain ⟨_,_,_,_,v⟩ := (t a).mp ha
    exact j.output_mem_of_pairMember v
  · intro a ha
    obtain ⟨p,hp,v⟩ := (t a).mp ha
    exact ⟨p,hp,(e p a).mpr ⟨hp,v⟩⟩
  intro p q a b u v
  obtain ⟨_,Y,py,ya⟩ := (e p a).mp u
  obtain ⟨_,T,qt,tb⟩ := (e q b).mp v
  rw [← equiv py qt]
  exact ⟨fun eq => inj _ _ _ (eq ▸ ya) tb,fun eq => j.1.2 _ _ _ (eq ▸ ya) tb⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
