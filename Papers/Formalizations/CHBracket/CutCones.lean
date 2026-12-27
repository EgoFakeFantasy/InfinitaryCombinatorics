import Formalizations.CHBracket.MarkedHom

/-!
# Regular open values of conditions

The marked inequality holds in the internal algebras, with the
regularization of a cone as the Boolean value of its condition.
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

set_predicate Hull_d / hull_m (B R A U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧
    ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∃ x ∈ A, rd_entry0_sat_l(x,q,R)⟫

namespace System
variable (P : System S J) {A U V W : S.Domain}

abbrev Hull (A U) := Hull_d (S := S) P.B P.R A U
def Lower (A) := S.MemberSubset A P.B ∧
  ∀ p, S.mem p A → ∀ q, P.Has q → P.Le q p → S.mem q A
def Value (p U) := P.Open U ∧ S.mem p U ∧ ∀ A, P.Open A → S.mem p A → S.MemberSubset U A

theorem hull (A : S.Domain) : ∃ U, P.Hull A U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ U, t := ⟪p ∈ B | ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∃ x ∈ A, rd_entry0_sat_l(x,q,R)⟫
  exact ⟨U,t⟩

theorem open_hull (s : S.MemberSubset A P.B) (t : P.Hull A U) : P.Open U := by
  refine ⟨fun _ h => ((t _).mp h).1,?_,?_⟩
  · intro p h q m e
    obtain ⟨k,g⟩ := (t _).mp h
    exact (t _).mpr ⟨m,fun x y u => g _ y (P.trans y m k u e)⟩
  intro p k h
  refine (t _).mpr ⟨k,fun q m e => ?_⟩
  obtain ⟨r,n,d,g⟩ := h q m e
  obtain ⟨x,b,u⟩ := ((t _).mp g).2 _ n (P.refl n)
  exact ⟨x,b,P.trans (s _ b) n m u d⟩

theorem hull_least (o : P.Open V) (s : S.MemberSubset A V) (t : P.Hull A U) :
    S.MemberSubset U V := by
  intro p h
  obtain ⟨k,u⟩ := (t _).mp h
  refine o.2.2 p k (fun q m e => ?_)
  obtain ⟨x,b,g⟩ := u q m e
  exact ⟨x,o.1 _ (s _ b),g,s _ b⟩

theorem into_hull (l : P.Lower A) (t : P.Hull A U) : S.MemberSubset A U :=
  fun _ h => (t _).mpr ⟨l.1 _ h,fun q m e => ⟨q,l.2 _ h _ m e,P.refl m⟩⟩

theorem value (h : P.Has p) : ∃ U, P.Value p U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ A, a := ⟪q ∈ B | rd_entry0_sat_l(q,p,R)⟫
  have l : P.Lower A := by
    refine ⟨fun _ m => ((a _).mp m).1,?_⟩
    intro q t x m e
    obtain ⟨k,u⟩ := (a _).mp t
    exact (a _).mpr ⟨m,P.trans m k h e u⟩
  obtain ⟨U,u⟩ := P.hull A
  refine ⟨U,P.open_hull l.1 u,P.into_hull l u _ ((a _).mpr ⟨h,P.refl h⟩),?_⟩
  intro V v p'
  exact P.hull_least v (fun q t => v.2.1 _ p' q (l.1 _ t) ((a _).mp t).2) u

theorem value_early (k : S.mem i J) (l : P.Level i p) (v : P.Value p U) :
    P.Early i U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  let L := P.L
  obtainₛ A, t := ⟪x ∈ B | ∃ a ∈ B, Project_d(B,R,L,i,x,a) ∧ a ∈ U⟫
  have h : P.Open A := by
    refine ⟨fun _ m => ((t _).mp m).1,?_,?_⟩
    · intro x hx y hy yx
      obtain ⟨m,a,_,u,g⟩ := (t x).mp hx
      obtain ⟨b,s⟩ := P.cut k hy
      exact (t _).mpr ⟨hy,b,s.1,s,v.1.2.1 _ g _ s.1 (P.project_le hy m yx s u)⟩
    intro x hx d
    obtain ⟨a,g⟩ := P.cut k hx
    refine (t _).mpr ⟨hx,a,g.1,g,v.1.2.2 _ g.1 ?_⟩
    intro y m r
    obtain ⟨b,n⟩ := P.cut k m
    obtain ⟨z,j,e,f⟩ := P.extend k hx g (P.level n) (P.least n (P.level g) r)
    obtain ⟨w,q,l',w'⟩ := d _ j e
    obtain ⟨_,c,_,s,t'⟩ := (t _).mp w'
    have cb := P.project_le q j l' s f
    obtain ⟨u,hu,uy,uc⟩ := P.extend k m n (P.level s) cb
    exact ⟨u,hu,uy,v.1.2.1 _ t' _ hu (P.weaker uc)⟩
  have a := v.2.2 _ h ((t _).mpr ⟨l.1,p,l.1,P.self l,v.2.1⟩)
  intro x e y _ u
  obtain ⟨_,_,_,b,c⟩ := (t _).mp (a x e)
  exact P.unique b u ▸ c

end System

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)

theorem inequality {d U V W} (g : m.Maps d p) (a : P.Value d U) (b : Q.Value p V)
    (t : π.Maps V W) : S.MemberSubset U W :=
  a.2.2 _ (π.range t) (π.marked g t b.2.1)

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
