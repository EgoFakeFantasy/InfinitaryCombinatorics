import Formalizations.UniversalNull.SpatialBook
import Formalizations.UniversalNull.LaneForest
import Formalizations.UniversalNull.DiagonalLaw

/-! Simultaneous automorphisms for any system of admissible maps
realizing the composition of the prefix permutations. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Joint_d / joint_m (w P X π B R b A T C D V f h) in M using I₀ :=
  ⟪∃ N ∈ w, ∃ g l d H, pieces_sat_l(w,P,X,N,f) ∧ reorders_sat_l(w,P,B,R,f,g) ∧
    entry_sat_l(b,b,g) ∧ entry_sat_l(f,l,π) ∧ check_sat_l(b,l,d) ∧
    namedSpatial_sat_l(B,R,A,T,d,H) ∧ RandomInput.diagonal_sat_l(B,R,C,g,H,D,V,h)⟫

set_predicate JointAction_d / jointAction_m (w P X π B R b A T C D V F G ψ) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(ψ,F,G) ∧
    (∀ h, h ∈ G ↔ ∃ f, entry_sat_l(f,h,ψ)) ∧
    ∀ f h, entry_sat_l(f,h,ψ) ↔ f ∈ F ∧ Joint_d(w,P,X,π,B,R,b,A,T,C,D,V,f,h)⟫
end
local_alias "joint" => Joint_d pairs w P X π B R b A T C D V

theoremₛ joint_order (one : joint f h) :
    M.IsSetBijectionFromTo pairs h D D ∧
    ∀ x y u v, ent x u h → ent y v h → (ent x y V ↔ ent u v V) := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,act⟩ := one
  exact ⟨act.1,act.2.1⟩

include enum onto hw sys ord top names pool step reg book

include py big fixed fam in
theoremₛ joint_exists (hN : M.mem N w) (fp : Pieces_d pairs w P X N f) : ∃ h, joint f h := by
  obtain_dep ⟨g,aut,read⟩ := forest_motion Z hw py hN sys fp
  obtain_dep ⟨l,fl⟩ := book.1 f ((fam f).mpr ⟨N,hN,fp⟩)
  obtain_dep ⟨_,r,adm⟩ := book.2.1 f l fl
  obtain_dep ⟨d,H,h,cf,_,named,_,act⟩ := spatialLift_in_model Z enum onto w P l r B R b A T t W C S
    D V z g hw py adm ord step.base top names pool step big reg aut
  have order : Reorders_d M w P B R f g := ⟨aut,read⟩
  exact ⟨h,N,hN,g,l,d,H,fp,order,fixed f g order,fl,cf,named,act⟩

theoremₛ joint_comp (one : joint f₁ h₁) (two : joint f₂ h₂) (three : joint f₃ h₃)
    (comp : ∀ k x l y, Point_d M f₃ k x l y ↔ ∃ i v, Point_d M f₁ k x i v ∧ Point_d M f₂ i v l y)
    (xy : ent x y h₁) (yu : ent y u h₂) : ent x u h₃ := by
  obtain_dep ⟨n,_,g₁,F₁,d₁,H₁,p₁,a₁,fix,op₁,c₁,name₁,m₁⟩ := one
  obtain_dep ⟨m,_,g₂,F₂,d₂,H₂,_,a₂,_,op₂,c₂,name₂,m₂⟩ := two
  obtain_dep ⟨l,_,g₃,F₃,d₃,H₃,_,a₃,_,op₃,c₃,name₃,m₃⟩ := three
  have base := reorders_comp Z sys p₁ comp a₁ a₂ a₃
  obtain_dep ⟨_,_,adm₁⟩ := book.2.1 f₁ F₁ op₁
  obtain_dep ⟨_,_,adm₂⟩ := book.2.1 f₂ F₂ op₂
  exact diagonal_product Z enum onto ord top names hw adm₁.1.1 adm₂.1.1 adm₂.1.2.2.2.1
    (book.2.2 _ _ _ _ _ _ op₁ op₂ op₃ comp)
    c₁ c₂ c₃ name₁ name₃ name₂ step a₁.1 a₂.1 fix base pool reg m₁ m₂ m₃ xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
