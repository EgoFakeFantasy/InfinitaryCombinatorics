import Formalizations.CHBracket.CutTables

/-!
# Both ground systems have exact projections

On the second system one uses the images of the indices under σ.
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

theorem level₂ (u : S.mem i C.J) :
    T.second.Has p ∧ Rd_entry_d i p C.F ↔ T.second.Level (T.σ i) p :=
  ⟨fun h => (C.codomain u h.1).mp h.2,fun h => ⟨h.1,(C.codomain u h.1).mpr h⟩⟩

theorem cut₂ (u : S.mem i C.J) :
    Project_d (S := S) T.second.B T.second.R C.F i p a ↔ T.second.Cut (T.σ i) p a := by
  constructor
  · rintro ⟨h,e,l,g⟩
    exact ⟨(C.level₂ u).mp ⟨h,e⟩,l,fun _ m b => g _ m ((C.codomain u m).mpr b)⟩
  rintro ⟨h,l,g⟩
  exact ⟨h.1,(C.codomain u h.1).mpr h,l,fun _ m b => g _ m ((C.codomain u m).mp b)⟩

def target : System S C.J where
  z := T.W.zfc
  B := T.second.B
  R := T.second.R
  L := C.F
  order := T.second.laws.1
  mono := by
    intro i u j v l p hp t
    have a := (C.scope _).mp u
    have b := (C.scope _).mp v
    exact (C.codomain v hp).mpr (T.second.level_mono (T.σ_valid b.2)
      (.inr ((T.σ_mem a.2 b.2).mp l)) ((C.codomain u hp).mp t))
  lift := by
    intro i u p hp
    have v := T.σ_valid ((C.scope _).mp u).2
    obtain ⟨a,h,t⟩ := T.second.lift v hp
    refine ⟨a,(C.cut₂ u).mpr h,fun q m l e => ?_⟩
    obtain ⟨r,b,c⟩ := t _ ((C.codomain u m).mp l) e
    exact ⟨r,b.1,b.2.1,(C.cut₂ u).mpr c⟩

theorem pair (t : T.Product T.κ₁ r s) : ∃ d, S.mem d C.D ∧ KPair_d S d r s := by
  obtain ⟨d,e⟩ := (kp_pair_l T.W.kp).total r s
  exact ⟨d,(C.car _).mpr ⟨_,_,e,t⟩,e⟩

theorem parts (m : S.mem d C.D) (u : KPair_d S d r s) : T.Product T.κ₁ r s := by
  obtain ⟨_,_,p,t⟩ := (C.car _).mp m
  obtain ⟨rfl,rfl⟩ := (kp_pair_l T.W.kp).injective u p
  exact t

theorem poset : Poset_d (S := S) C.D C.V := by
  refine ⟨?_,?_,?_⟩
  · intro d m
    obtain ⟨r,s,u,t⟩ := (C.car _).mp m
    exact (C.order m m u u).mpr ⟨T.first.refl t.1,T.first.refl t.2.1.1⟩
  · intro d m e n f o l h
    obtain ⟨r,s,u,t⟩ := (C.car _).mp m
    obtain ⟨x,y,v,g⟩ := (C.car _).mp n
    obtain ⟨a,b,k,z⟩ := (C.car _).mp o
    obtain ⟨rx,sy⟩ := (C.order m n u v).mp l
    obtain ⟨xa,yb⟩ := (C.order n o v k).mp h
    exact (C.order m o u k).mpr ⟨T.first.trans t.1 g.1 z.1 rx xa,
      T.first.trans t.2.1.1 g.2.1.1 z.2.1.1 sy yb⟩
  intro d m e n l h
  obtain ⟨r,s,u,t⟩ := (C.car _).mp m
  obtain ⟨x,y,v,g⟩ := (C.car _).mp n
  obtain ⟨rx,sy⟩ := (C.order m n u v).mp l
  obtain ⟨xr,ys⟩ := (C.order n m v u).mp h
  have r' := T.first.anti t.1 g.1 rx xr
  have s' := T.first.anti t.2.1.1 g.2.1.1 sy ys
  subst x y
  exact kpair_unique_l S T.W.zfc.1 u v

theorem project (u : S.mem i C.J) (m : S.mem d C.D) (n : S.mem e C.D)
    (t : KPair_d S d r s) (v : KPair_d S e r a) (g : T.first.Cut i s a) :
    Project_d (S := S) C.D C.V C.E i d e := by
  have a' := (C.scope _).mp u
  have f' := C.parts m t
  refine ⟨n,(C.domain u n v).mpr (T.product_cut a' f' g),
    (C.order m n t v).mpr ⟨T.first.refl f'.1,g.2.1⟩,?_⟩
  intro f l k z
  obtain ⟨x,y,p,_⟩ := (C.car _).mp l
  have h := (C.domain u l p).mp k
  obtain ⟨rx,sy⟩ := (C.order m l t p).mp z
  exact (C.order n l v p).mpr ⟨rx,g.2.2 _ h.2.1.1 h.2.1 sy⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
