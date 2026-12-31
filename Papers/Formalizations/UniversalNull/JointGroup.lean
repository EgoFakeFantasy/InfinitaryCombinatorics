import Formalizations.UniversalNull.JointMotion
import Formalizations.UniversalNull.DiagonalEvent

/-! Countable simultaneous action and its two restrictions. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
local_alias "joint" => Joint_d pairs w P X π B R b A T C D V
variable {U₀ V₀ D₀ K₀ G₀ : M.Domain}
  (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)

include enum onto hw py sys ord top names pool step big reg fixed fam book in
theoremₛ joint_group :
    ∃ G ψ U, JointAction_d pairs w P X π B R b A T C D V F G ψ ∧ card G F ∧ Action_d pairs D V G U := by
  obtainₛ Q,space := ⟪D ⟶ D⟫ using pairs
  have lift {n f} (hn : M.mem n w) (fp : Pieces_d pairs w P X n f) : ∃ h, joint f h :=
    joint_exists Z enum onto hw py sys ord top names pool step big reg fixed fam book hn fp
  obtainₛ ψ,ff,read := ⟪f ∈ F ↦ h ∈ Q | joint_sat_l(w,P,X,π,B,R,b,A,T,C,D,V,f,h)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    exact lift hn fp
  case unique =>
    intro f hf h₁ h₂ one two
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
    exact lift_unique Z hw sys.1 (move := joint) (fun h => joint_order Z h)
      (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy =>
        joint_comp Z enum onto hw sys ord top names pool step reg book i j k p uv vy) lift fp one two
  case bound => exact fun _ h _ one => (space h).mpr (joint_order Z one).1.1.1
  obtainₛ G,ran := ⟪ranₛ(ψ)⟫
  have fn' : fn ψ F G := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro f hf
    obtain_dep ⟨h,_,fh⟩ := ff.2.2 f hf
    exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩
  have group : JointAction_d pairs w P X π B R b A T C D V F G ψ := ⟨fn',ran,read⟩
  obtain_dep ⟨U,act⟩ := lift_group Z hw py sys.1 (move := joint) (fun h => joint_order Z h)
      (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy =>
        joint_comp Z enum onto hw sys ord top names pool step reg book i j k p uv vy) fam group
  exact ⟨G,ψ,U,group,family_size Z ff ran,act⟩

include group in
theoremₛ joint_extends (act : Acts_d pairs w P B R D₀ V₀ F G₀ r)
    (emb : Embedding_d pairs C p D₀ V₀ z D V H Y)
    (proj : ∀ x q, ent x q p ↔ M.mem x C ∧ ∃ s, KPair_d M x q s) :
    ExtendsAction_d M F r H G ψ := by
  intro f hf l fl
  obtain_dep ⟨h,hh,fh⟩ := group.1.2.2 f hf
  obtain_dep ⟨_,_,_,g,_,_,_,_,order,_,_,_,_,diag⟩ := (group.2.2 f h).mp fh
  obtain_dep ⟨_,i,aut,read,lift⟩ := (act.2.2 f l).mp fl
  have eq := (show M.IsSetRelation pairs i from aut.graph).eq_of_pairMember_iff Z.1 order.1.graph
    (fun q t => (read q t).trans (order.2 q t).symm)
  subst i
  exact ⟨h,hh,fh,fun _ _ _ _ xy xu yv => diagonal_on_first Z aut lift diag emb proj xy xu yv⟩

variable (M : Structure.{u}) in
set_predicate JointEvents_d / jointEvents_m (P π F ψ L) in M :=
  ⟪∀ f ∈ F, ∀ h, entry_sat_l(f,h,ψ) → ∃ g, entry_sat_l(f,g,π) ∧
    ∀ U Y a b, pre_sat_l(P,g,U,Y) → entry_sat_l(U,a,L) → entry_sat_l(Y,b,L) → entry_sat_l(b,a,h)⟫

include enum onto hw py ord top names pool step reg book group in
theoremₛ joint_events (values : Evaluates_d M w P B R b A C D k U₀) :
    JointEvents_d M P π F ψ U₀ := by
  intro f _ h fh
  obtain_dep ⟨_,_,_,g,l,d,H,_,order,fix,fl,cf,named,diag⟩ := (group.2.2 f h).mp fh
  obtain_dep ⟨_,_,adm⟩ := book.2.1 f l fl
  refine ⟨l,fl,?_⟩
  intro U Y i j pre ui yj
  obtain_dep ⟨cl,r,cr,ev⟩ := (values.2 U i).mp ui
  obtain_dep ⟨_,s,cs,ev'⟩ := (values.2 Y j).mp yj
  exact diagonal_event Z enum onto ord top names hw py adm.1 cf named values.1 cr cs cl pre
    pool step order.1 fix reg diag ev ev'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
