import Formalizations.CHBracket.InternalMaximal
import YesMetaZFC.Model.Forcing.Boolean.RegularSet
import Formalizations.CHBracket.CutSystem

/-!
# Regular open sets in the ambient ground

The full carrier is used as the omitted zero of the forcing preorder.
All joins considered here are taken in the internal algebra. In
particular a family may contain internally finite nonstandard lists.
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
variable {J i j p q a b c x y : S.Domain}

set_predicate Open_d / open_m (B R U) in S :=
  ⟪U ⊆ B ∧
   (∀ x ∈ U, ∀ y ∈ B, rd_entry0_sat_l(y,x,R) → y ∈ U) ∧
    ∀ x ∈ B, (∀ y ∈ B, rd_entry0_sat_l(y,x,R) → ∃ z ∈ B, rd_entry0_sat_l(z,y,R) ∧ z ∈ U) → x ∈ U⟫

set_predicate Early_d / early_m (B R L i U) in S :=
  ⟪∀ p ∈ U, ∀ a ∈ B, Project_d(B,R,L,i,p,a) → a ∈ U⟫

set_predicate Inter_d / inter_m (A B C) in S :=
  ⟪∀ p, p ∈ C ↔ p ∈ A ∧ p ∈ B⟫

set_predicate Complement_d / complement_m (B R U V) in S :=
  ⟪∀ p, p ∈ V ↔ p ∈ B ∧ ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → q ∉ U⟫

namespace System
variable (P : System S J) {U V W X K : S.Domain}

abbrev Open (A) := Open_d (S := S) P.B P.R A
abbrev Early (i A) := Early_d (S := S) P.B P.R P.L i A
abbrev Neg (U V) := Complement_d (S := S) P.B P.R U V
def Algebra (K) := ∀ A, S.mem A K ↔ P.Open A
abbrev kp := ZF.modelsKP (ZFC.models_zf_l P.z)
abbrev zf := ZFC.models_zf_l P.z

theorem nz (h : P.Has p) : p ≠ P.B := fun e => KP.mem_irrefl_d P.kp _ (e ▸ h)
theorem regular_iff : P.Open U ↔ Ropen_d (M := S) P.B P.R P.B U := by
  constructor
  · rintro ⟨s,l,t⟩
    exact ⟨fun _ h => ⟨s _ h,P.nz (s _ h)⟩,
      fun x y _ h k => l x k y h.1 h.2.2,fun p hp _ g =>
        t p hp (fun q h e => (g q ⟨h,P.nz h,e⟩).imp fun _ u => ⟨u.1.1,u.1.2.2,u.2⟩)⟩
  rintro ⟨s,l,t⟩
  exact ⟨fun _ h => (s _ h).1,fun x h y hy e => l x y (s _ h).1 ⟨hy,P.nz hy,e⟩ h,
    fun x hx d => t x hx (P.nz hx) (fun y h => (d y h.1 h.2.2).imp fun _ g =>
      ⟨⟨g.1,P.nz g.1,g.2.1⟩,g.2.2⟩)⟩

theorem algebra : ∃ K, P.Algebra K := by
  obtain ⟨K,k⟩ := ropen_family_l P.zf P.B P.R P.B
  exact ⟨K,fun _ => (k _).trans P.regular_iff.symm⟩

theorem top : P.Open P.B :=
  ⟨fun _ x => x,fun _ _ _ x _ => x,fun _ x _ => x⟩
theorem top_early : P.Early i P.B := fun _ _ _ h _ => h

theorem meet (u : P.Open U) (v : P.Open V) :
    ∃ W, P.Open W ∧ Inter_d (S := S) U V W := by
  obtain ⟨_,o,h⟩ := ropen_inter_l P.zf (P.regular_iff.mp u) (P.regular_iff.mp v)
  exact ⟨_,P.regular_iff.mpr o,h⟩

theorem meet_early (u : P.Early i U) (v : P.Early i V) (h : Inter_d (S := S) U V W) :
    P.Early i W := by
  intro p m a n t
  obtain ⟨r,s⟩ := (h p).mp m
  exact (h _).mpr ⟨u _ r _ n t,v _ s _ n t⟩

theorem complement (U : S.Domain) : ∃ V, P.Neg U V := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ V, v := ⟪p ∈ B | ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → q ∉ U⟫
  exact ⟨V,v⟩

theorem disjoint (n : P.Neg U V) (u : S.mem p U) (v : S.mem p V) : False :=
  ((n p).mp v).2 _ ((n p).mp v).1 (P.refl ((n p).mp v).1) u

theorem neg_open (u : P.Open U) (n : P.Neg U V) : P.Open V := by
  refine ⟨fun _ h => ((n _).mp h).1,?_,?_⟩
  · intro p m q h e
    obtain ⟨hp,t⟩ := (n _).mp m
    exact (n q).mpr ⟨h,fun x l g => t x l (P.trans l h hp g e)⟩
  intro p m d
  refine (n p).mpr ⟨m,fun q h e x => ?_⟩
  obtain ⟨r,g,t,v⟩ := d q h e
  exact P.disjoint n (u.2.1 _ x _ g t) v

theorem neg_early (k : S.mem i J) (u : P.Open U) (h : P.Early i U) (n : P.Neg U V) :
    P.Early i V := by
  intro p m a ha t
  obtain ⟨hp,v⟩ := (n _).mp m
  refine (n _).mpr ⟨ha,fun q hq qa x => ?_⟩
  obtain ⟨b,g⟩ := P.cut k hq
  obtain ⟨r,l,e,s⟩ := P.extend k hp t (P.level g) (P.least g (P.level t) qa)
  exact v r l e (u.2.1 _ (h _ x _ g.1 g) _ l (P.weaker s))

theorem neg_neg (u : P.Open U) (n : P.Neg U V) : P.Neg V U := by
  intro p
  constructor
  · intro h
    exact ⟨u.1 _ h,fun q m e t => P.disjoint n (u.2.1 _ h _ m e) t⟩
  rintro ⟨m,t⟩
  refine u.2.2 p m (fun q h e => ?_)
  by_contra r
  exact t q h e ((n q).mpr ⟨h,fun a k l b => r ⟨a,k,l,b⟩⟩)

theorem early_mono (l : S.mem i J) (m : S.mem j J) (e : i = j ∨ S.mem i j)
    (u : P.Open U) (t : P.Early i U) : P.Early j U := by
  intro p h a _ v
  obtain ⟨b,g⟩ := P.cut l v.1
  exact u.2.1 _ (t _ h _ g.1 (P.compose l m e (u.1 _ h) v g)) _ v.1 (P.weaker g)

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
