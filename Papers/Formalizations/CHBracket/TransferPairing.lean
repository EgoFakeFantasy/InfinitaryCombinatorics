import Formalizations.CHBracket.TransferPattern
import Formalizations.CHBracket.ColorRequests

/-!
# Pairing all nodes with one potential collision

Strengthen every root in the second component to the restriction
of r. The resulting rectangle entries are a tree in the synchronized
product. Restriction along every edge commutes with this operation.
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
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}

namespace Pattern
variable {C} (t : C.Pattern b N E I D W)
include t

def Paired (T : Lifted S κ w) (D r a x e : S.Domain) :=
  ∃ s q, Rd_entry_d x s D ∧ T.first.Meet s a q ∧ KPair_d S e r q


variable {g L P o : S.Domain} (h : T.first.Has r) (a' : T.first.Cut κ r a) (l : T.ground.Le a b)
include h a' l

omit h in
theorem update (v : Rd_entry_d x s D) :
    ∃ q, T.first.Meet s a q ∧ T.first.Cut κ q a :=
  T.first.extend (.inr T.move) (t.nodes.bound_l v).2 (t.root _ _ v) a'.1
    ((T.lower_order ((T.lower _).mpr a'.1) t.base).mp l)

omit h in
theorem updated (v : Rd_entry_d x s D) (m : T.first.Meet s a q) : T.first.Cut κ q a := by
  obtain ⟨p,e,u⟩ := t.update a' l v
  exact T.first.meet_unique e m ▸ u

theorem pair_table :
    ∃ P, Fn0_d N C.D P ∧ ∀ x e, Rd_entry_d x e P ↔ S.mem x N ∧ Paired T D r a x e := by
  have Z := T.W.zf
  let B := T.first.B
  let R := T.first.R
  let Y := C.D
  let K := kp_pair_l T.W.kp
  obtainₛ P,fn,f := ⟪x ∈ N ↦ e ∈ Y | ∃ s q, rd_entry0_sat_l(x,s,D) ∧
    meet_sat_l(B,R,s,a,q) ∧ kpair0_sat_l(e,r,q)⟫ using K
  case total =>
    intro x k
    obtain ⟨s,_,m⟩ := t.nodes.2.1 _ k
    obtain ⟨q,u,_⟩ := t.update a' l m
    obtain ⟨e,b⟩ := K.total r q
    exact ⟨e,s,q,m,u,b⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,v,e,i⟩ ⟨_,_,w,g,j⟩
    obtain rfl := (fn0_function_l T.W.kp t.nodes).1.2 _ _ _ v w
    obtain rfl := T.first.meet_unique e g
    exact kpair_unique_l S T.W.zfc.1 i j
  case bound =>
    rintro _ _ _ ⟨s,q,v,e,i⟩
    exact (C.car _).mpr ⟨_,_,i,h,T.first.total e.1,a,a'.1.1,a',t.updated a' l v e⟩
  exact ⟨P,fn0_of_function_l T.W.kp fn,f⟩

omit h a' l in
theorem column (f : ∀ x e, Rd_entry_d x e P → Paired T D r a x e) (i : Rd_entry_d x s D)
    (j : Rd_entry_d x e P) : ∃ q, T.first.Meet s a q ∧ KPair_d S e r q := by
  obtain ⟨v,q,k,u,n⟩ := f _ _ j
  obtain rfl := (fn0_function_l T.W.kp t.nodes).1.2 _ _ _ k i
  exact ⟨q,u,n⟩

omit h l in
theorem pair_tree (p : Fn0_d N C.D P) (f : ∀ x e, Rd_entry_d x e P → Paired T D r a x e) :
    C.Tree N E I P := by
  refine ⟨t.fin,t.cuts,p,?_,?_,t.inc⟩
  · intro x i e v j
    obtain ⟨s,q,w,m,k⟩ := f _ _ j
    have n := (p.bound_l j).2
    have z := (t.cuts.bound_l v).2
    have o := (C.scope _).mp z
    have y := T.first.at_level o.2 (t.level _ _ _ v w) (T.first.level_mono o.2 o.1 a'.1) m
    exact ⟨n,(C.domain z n k).mpr ⟨(C.parts n k).1,y,(C.parts n k).2.2⟩⟩
  intro x y i d e link u v j
  obtain ⟨s,q,k,m,g⟩ := f _ _ v
  obtain ⟨w,z,l,n,h⟩ := f _ _ j
  have a := (t.cuts.bound_l u).2
  have o := (C.scope _).mp a
  have cut := T.first.restrict_meet o.2 (t.nodes.bound_l l).2
    (T.first.level_mono o.2 o.1 a'.1) n (t.cut _ _ _ _ _ link u k l) m
  exact C.project a (p.bound_l j).2 (p.bound_l v).2 h g cut

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
