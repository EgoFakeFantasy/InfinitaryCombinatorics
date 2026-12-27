import Formalizations.CHBracket.ColorLocal

/-!
# Extending a local colouring to a total name

On conditions incompatible with the chosen condition use a fixed colour.
The union has dense decisions, is downward closed and never assigns two
colours to the same ordered pair at a condition.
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

namespace Palette
open Object
variable {κ d B R L F D V b p q r f x y a n i j : S.Domain}
local notation "under" => YesMetaZFC.Model.Forcing.Internal.Below_d S D V D

set_predicate Shows_d / shows_m (D V b f p n q x y a) in S :=
  ⟪(YesMetaZFC.Model.Forcing.Internal.below_sat_l(D,V,D,q,p) ∧
    sees_sat_l(D,V,b,f,q,x,y,a)) ∨
    (¬ cmp_sat_l(D,V,D,q,p) ∧ Formula.satisfies_extensionalEq_iff_eq(a,n))⟫

structure Default (κ d D V b f p n : S.Domain) : Prop where
  O : Cond_order_d S D V D
  clean : Neg_d S D V D (Fault_d (S := S) κ d D V b f) p
  hp : S.mem p D
  tag : S.mem n d
  nonzero : ∀ q, S.mem q D → q ≠ D

namespace Default
variable (H : Default (S := S) κ d D V b f p n) {u : S.Domain}

theorem flip (h : Shows_d (S := S) D V b f p n q x y a) :
    Shows_d (S := S) D V b f p n q y x a := by
  rcases h with ⟨e,r,l⟩ | t
  · exact .inl ⟨e,l,r⟩
  exact .inr t

include H

theorem lower (i : S.mem q D) (j : S.mem r D) (l : Entry_d S r q V)
    (t : Shows_d (S := S) D V b f p n q x y a) : Shows_d (S := S) D V b f p n r x y a := by
  have lt : under r q := ⟨j,H.nonzero _ j,l⟩
  rcases t with ⟨m,t⟩ | ⟨w,e⟩
  · exact .inl ⟨below_trans_l H.O H.hp lt m,sees_lower H.O i lt t⟩
  exact .inr ⟨fun ⟨_,s,u⟩ => w ⟨_,below_trans_l H.O i s lt,u⟩,e⟩

theorem unique (i : S.mem x κ) (j : S.mem y κ) (k : S.mem a d) (t : S.mem u d)
    (v : Shows_d (S := S) D V b f p n q x y a)
    (w : Shows_d (S := S) D V b f p n q x y u) : a = u := by
  have cmp (l : under q p) : Cmp_d S D V D q p :=
    ⟨q,below_refl_l H.O l.1 l.2.1,l.2.2⟩
  rcases v with ⟨l,s⟩ | ⟨l,s⟩ <;> rcases w with ⟨m,r⟩ | ⟨m,r⟩
  · by_contra ne
    exact H.clean q l ⟨x,i,y,j,.inl ⟨a,k,u,t,ne,s,r⟩⟩
  · exact (m (cmp l)).elim
  · exact (l (cmp m)).elim
  exact s.trans r.symm

theorem dense (i : S.mem x κ) (j : S.mem y κ) (s : S.mem q D) :
    ∃ r, S.mem r D ∧ Entry_d S r q V ∧ ∃ a, S.mem a d ∧ Shows_d (S := S) D V b f p n r x y a := by
  by_cases c : Cmp_d S D V D q p
  · obtain ⟨r,l,k⟩ := c
    have e : under r p := ⟨l.1,l.2.1,k⟩
    have t : ∃ v, under v r ∧ ∃ a, S.mem a d ∧ Sees_d (S := S) D V b f v x y a := by
      by_contra ne
      exact H.clean r e ⟨x,i,y,j,.inr ne⟩
    obtain ⟨v,g,a,u,z⟩ := t
    exact ⟨v,g.1,(below_trans_l H.O s g l).2.2,a,u,.inl ⟨below_trans_l H.O H.hp g e,z⟩⟩
  exact ⟨q,s,H.O.refl _ s,n,H.tag,.inr ⟨c,rfl⟩⟩

end Default



variable (P : Run S κ) (h : P.Row κ D V) {U : S.Domain → Prop}
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
    {c : (P.ext D V U).Domain} (v : Qval_d S D V D U f c)
include h gen m v

theorem shows_truth (paint : Paint_d (pairing m.zfc) (e d) (e κ) c) (g : U p)
    (n : S.Domain) (i : S.mem x κ) (j : S.mem y κ) (k : S.mem a d) :
    (∃ q, U q ∧ Shows_d (S := S) D V P.b f p n q x y a) ↔
    Edge_d (pairing m.zfc) c (e x) (e y) (e a) := by
  rw [← sees_truth P h gen m v paint i j k]
  constructor
  · rintro ⟨q,t,⟨_,s⟩|⟨u,_⟩⟩
    · exact ⟨q,t,s⟩
    obtain ⟨r,l,rq,rp⟩ := gen.directed q p t g
    have hr := gen.proper _ l
    exact (u ⟨r,⟨hr.1,hr.2,rq⟩,rp⟩).elim
  rintro ⟨q,t,s⟩
  obtain ⟨r,l,rq,rp⟩ := gen.directed q p t g
  have hr := gen.proper _ l
  exact ⟨r,l,.inl ⟨⟨hr.1,hr.2,rp⟩,
    sees_lower (P.stable h).1.order (gen.proper _ t).1 ⟨hr.1,hr.2,rq⟩ s⟩⟩

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
