import Formalizations.UniversalNull.UnaryAdmissible
import Formalizations.UniversalNull.PointLift

/-! Spatial realizations of the same abstract prefix group. The composition
law is stated on all old points, including the exceptional all-one input. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate SpatialBook_d / spatialBook_m (w P F π) in M using I₀ :=
  ⟪(∀ f ∈ F, ∃ h, entry_sat_l(f,h,π)) ∧
    (∀ f h, entry_sat_l(f,h,π) → f ∈ F ∧ ∃ r, admissible_sat_l(w,P,h,r)) ∧
    ∀ f g j h i v, entry_sat_l(f,h,π) → entry_sat_l(g,i,π) → entry_sat_l(j,v,π) →
      (∀ k x l y, point_sat_l(j,k,x,l,y) ↔ ∃ m u, point_sat_l(f,k,x,m,u) ∧ point_sat_l(g,m,u,l,y)) →
      ∀ x y z, entry_sat_l(x,y,h) → entry_sat_l(y,z,i) → entry_sat_l(x,z,v)⟫

set_predicate UnaryBook_d / unaryBook_m (w P F π) in M using I₀ :=
  ⟪SpatialBook_d(w,P,F,π) ∧ ∀ f h, entry_sat_l(f,h,π) → unaryAction_sat_l(w,P,f,h)⟫
end

variable (hw : M.IsOmega w) (py : pow P w) (cart : prod X w P)
include hw py

theoremₛ compose_unary (act : UnaryAction_d pairs w P f₁ h₁)
    (act' : UnaryAction_d pairs w P f₂ h₂) (last : UnaryAction_d pairs w P f₃ h₃)
    (pieces : Pieces_d pairs w P X n f₃)
    (comp : ∀ k x l y, Point_d M f₃ k x l y ↔ ∃ i v, Point_d M f₁ k x i v ∧ Point_d M f₂ i v l y)
    (xy : ent x y h₁) (yu : ent y u h₂) : ent x u h₃ := by
  apply write_unary Z hw py pieces last (act.1.input_mem_of_pairMember xy)
    (act'.1.output_mem_of_pairMember yu)
  rcases act.2 x y xy with ⟨rfl,rfl⟩ | ⟨k,hk,l,hl,a,ha,c,hc,xa,yc,ac⟩
  · rcases act'.2 _ u yu with ⟨_,rfl⟩ | ⟨k,hk,_,_,_,_,_,_,code,_⟩
    · exact .inl ⟨rfl,rfl⟩
    exact ((unary_read Z code).2 hk).elim
  rcases act'.2 y u yu with ⟨rfl,_⟩ | ⟨i,hi,j,hj,d,hd,s,hs,yd,us,ds⟩
  · exact ((unary_read Z yc).2 hl).elim
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py hl hi hc hd yc yd
  exact .inr ⟨k,hk,j,hj,a,ha,s,hs,xa,us,(comp k a j s).mpr ⟨l,c,ac,ds⟩⟩

include cart in
theoremₛ unary_book (fam : Family_d pairs w P X F) : ∃ π, UnaryBook_d pairs w P F π := by
  obtainₛ A,space := ⟪P ⟶ P⟫ using pairs
  obtainₛ B,un := ⟪F ∪ A⟫
  obtainₛ π,_rel,law := ⟪f,h ∈ B | f ∈ F ∧ unaryAction_sat_l(w,P,f,h)⟫ using pairs
  have use f h (fh : ent f h π) := ((law f h).mp fh).2.2
  refine ⟨π,⟨?_,?_,?_⟩,fun f h fh => (use f h fh).2⟩
  · intro f hf
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
    obtain_dep ⟨h,act⟩ := unary_action Z hw py cart fp
    exact ⟨h,(law f h).mpr ⟨(un f).mpr (.inl hf),(un h).mpr (.inr ((space h).mpr act.1)),hf,act⟩⟩
  · intro f h fh
    obtain ⟨hf,act⟩ := use f h fh
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    obtain_dep ⟨g,gp,rev⟩ := reverse_pieces Z fp
    obtain_dep ⟨r,other⟩ := unary_action Z hw py cart gp
    exact ⟨hf,r,unary_admissible Z hw py hn fp act gp rev other⟩
  intro f g j h i v fh gi jv comp x y z xy yz
  obtain_dep ⟨n,_,jp⟩ := (fam j).mp (use j v jv).1
  exact compose_unary Z hw py (use f h fh).2 (use g i gi).2 (use j v jv).2 jp comp xy yz

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
