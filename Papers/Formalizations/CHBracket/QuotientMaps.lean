import Formalizations.CHBracket.QuotientDense
import Formalizations.CHBracket.CutFactors

/-!
# Two ground maps to the common root

For a single copy take restriction to κ. For a marked pair take the
same restriction in either component. Above a prescribed stronger
root the two components can be strengthened independently.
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
variable {X Y U V W G' : S.Domain} {G : S.Domain → Prop}

structure Roots {T : Lifted S κ w} (C : T.Tables) where
  X : S.Domain
  Y : S.Domain
  one : Root (S := S) T.ground.B T.ground.R T.first.B T.first.R X
  two : Root (S := S) T.ground.B T.ground.R C.D C.V Y
  single : ∀ p g, Rd_entry_d p g X ↔ T.first.Has p ∧ T.first.Cut κ p g
  pair : ∀ d r s g, S.mem d C.D → KPair_d S d r s →
    (Rd_entry_d d g Y ↔ T.first.Cut κ r g ∧ T.first.Cut κ s g)

theorem single_map (T : Lifted S κ w) (O : Cond_order_d S T.ground.B T.ground.R T.ground.B) :
    ∃ X, Root (S := S) T.ground.B T.ground.R T.first.B T.first.R X ∧
      ∀ p g, Rd_entry_d p g X ↔ T.first.Has p ∧ T.first.Cut κ p g := by
  have Z := T.W.zf
  let B := T.first.B
  let R := T.first.R
  let L := T.first.L
  let A := T.ground.B
  let k := T.κ₁
  let I := kp_pair_l T.W.kp
  obtainₛ X,fn,f := ⟪p ∈ B ↦ a ∈ A | restrict_sat_l(k,B,R,L,κ,p,a)⟫ using I
  case total => exact fun _ h => T.first.cut (.inr T.move) h
  case unique => exact fun _ _ _ _ => T.first.unique
  case bound => exact fun _ _ _ h => (T.lower _).mpr h.1
  refine ⟨X,⟨O,T.first.laws.1,fn0_of_function_l T.W.kp fn,?_,?_⟩,f⟩
  · intro p q a b u v m
    obtain ⟨i,r⟩ := (f _ _).mp u
    obtain ⟨j,s⟩ := (f _ _).mp v
    exact (T.lower_order ((T.lower _).mpr r.1) ((T.lower _).mpr s.1)).mpr (T.first.mono i j m r s)
  intro p a b u v m
  obtain ⟨i,r⟩ := (f _ _).mp u
  obtain ⟨q,t,k⟩ := T.first.extend (.inr T.move) i r ((T.lower _).mp v)
    ((T.lower_order v ((T.lower _).mpr r.1)).mp m)
  exact ⟨q,(f _ _).mpr ⟨t.1,k⟩,t.2.1⟩

theorem roots (O : Cond_order_d S T.ground.B T.ground.R T.ground.B) : Nonempty C.Roots := by
  obtain ⟨X,o,f⟩ := single_map T O
  have Z := T.W.zf
  let D := C.D
  let A := T.ground.B
  let I := kp_pair_l T.W.kp
  obtainₛ Y,fn,h := ⟪d ∈ D ↦ a ∈ A | ∃ r s, kpair0_sat_l(d,r,s) ∧ rd_entry0_sat_l(r,a,X)⟫ using I
  case total =>
    intro d m
    obtain ⟨r,s,u,l⟩ := (C.car _).mp m
    obtain ⟨a,b⟩ := o.total l.1
    exact ⟨a,r,s,u,b⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,t,u⟩ ⟨_,_,v,k⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S t v
    exact o.unique u k
  case bound =>
    rintro _ _ _ ⟨_,_,_,u⟩
    exact (o.graph.bound_l u).2
  have pair (d r s a) (m : S.mem d C.D) (u : KPair_d S d r s) :
      Rd_entry_d d a Y ↔ T.first.Cut κ r a ∧ T.first.Cut κ s a := by
    obtain ⟨i,_,b,_,l,k⟩ := C.parts m u
    constructor
    · intro v
      obtain ⟨_,_,_,e,w⟩ := (h _ _).mp v
      obtain ⟨rfl,rfl⟩ := kpair_injective_l S u e
      have j := ((f _ _).mp w).2
      exact ⟨j,T.first.unique l j ▸ k⟩
    exact fun g => (h _ _).mpr ⟨m,r,s,u,(f _ _).mpr ⟨i,g.1⟩⟩
  have g := fn0_of_function_l T.W.kp fn
  refine ⟨⟨X,Y,o,⟨O,C.poset,g,?_,?_⟩,f,pair⟩⟩
  · intro d e a b u v m
    have i := (g.bound_l u).1
    have j := (g.bound_l v).1
    obtain ⟨r,s,k,z⟩ := (C.car _).mp i
    obtain ⟨x,y,l,t⟩ := (C.car _).mp j
    exact o.mono r x _ _ ((f _ _).mpr ⟨z.1,((pair _ _ _ _ i k).mp u).1⟩)
      ((f _ _).mpr ⟨t.1,((pair _ _ _ _ j l).mp v).1⟩) ((C.order i j k l).mp m).1
  intro d a b u v m
  have i := (g.bound_l u).1
  obtain ⟨r,s,k,z⟩ := (C.car _).mp i
  obtain ⟨l,t⟩ := (pair _ _ _ _ i k).mp u
  obtain ⟨x,w,e⟩ := o.lift _ _ _ ((f _ _).mpr ⟨z.1,l⟩) v m
  obtain ⟨y,n,j⟩ := o.lift _ _ _ ((f _ _).mpr ⟨z.2.1.1,t⟩) v m
  obtain ⟨hx,a'⟩ := (f _ _).mp w
  obtain ⟨hy,b'⟩ := (f _ _).mp n
  obtain ⟨q,l,p⟩ := C.pair (r := x) (s := y) ⟨hx,T.first.total hy,b,a'.1.1,a',b'⟩
  exact ⟨q,(pair _ _ _ _ l p).mpr ⟨a',b'⟩,(C.order l i p k).mpr ⟨e,j⟩⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
