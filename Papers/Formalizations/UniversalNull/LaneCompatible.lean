import Formalizations.UniversalNull.LaneFamily
import Formalizations.UniversalNull.DiagonalEvent

/-! The countable action restricts to the original motion on the first
algebra and acts on every evaluated clopen by its spatial image. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (grid : Bits_d M w I J o e) (fin : Finite_d pairs w I)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
local_alias "move" => Combined_d pairs w P X I J o e B R b A T C D V
variable (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
variable {ψ U₀ V₀ D₀ K₀ G₀ : M.Domain}
  (group : FullAction_d pairs w P X I J o e B R b A T C D V F G ψ)

include group in
theoremₛ full_extends (act : Acts_d pairs w P B R D₀ V₀ F G₀ r)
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
  refine ⟨h,hh,fh,?_⟩
  intro x y u v xy xu yv
  balance [diagonal_on_first]

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OnEvents_d / onEvents_m (w P X I J o e F ψ L) in M using I₀ :=
  ⟪∀ f ∈ F, ∀ h, entry_sat_l(f,h,ψ) → ∃ N ∈ w, ∃ g r,
    pieces_sat_l(w,P,X,N,f) ∧ operates_sat_l(w,P,I,J,o,e,N,f,g) ∧
    admissible_sat_l(w,P,g,r) ∧
    ∀ U Y a b, pre_sat_l(P,g,U,Y) → entry_sat_l(U,a,L) → entry_sat_l(Y,b,L) → entry_sat_l(b,a,h)⟫

include enum onto hw py sys grid fin ord top names pool step reg group in
theoremₛ full_events (values : Evaluates_d M w P B R b A C D k U₀) :
    OnEvents_d pairs w P X I J o e F ψ U₀ := by
  intro f _ h fh
  obtain_dep ⟨_,n,hn,g,l,d,H,fp,order,fix,op,cf,named,diag⟩ := (group.2.2 f h).mp fh
  obtain_dep ⟨g',inv,rev⟩ := reverse_pieces Z fp
  obtain_dep ⟨l',other⟩ := operation Z hw py sys.1 hn inv grid
  have adm := lane_admissible Z hw py hn fp grid fin op inv rev other
  refine ⟨n,hn,l,l',fp,op,adm,?_⟩
  intro U Y i j pre ui yj
  obtain_dep ⟨cl,r,cr,ev⟩ := (values.2 U i).mp ui
  obtain_dep ⟨_,s,cs,ev'⟩ := (values.2 Y j).mp yj
  exact diagonal_event Z enum onto ord top names hw py adm.1 cf named values.1 cr cs cl pre
    pool step order.1 fix reg diag ev ev'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
