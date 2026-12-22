import Formalizations.UniversalNull.DiagonalMap

/-! The automorphism of the full two-step Boolean algebra agrees on the
first complete subalgebra with the pullback by the given base automorphism. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

theoremₛ diagonal_on_first (aut : Aut_d M B R B g)
    (lift : Forest.Lift_d pairs B K L g l) (act : Diagonal_d pairs B R C g H D V h)
    (emb : Embedding_d pairs C f K L z D V F Y)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (ab : ent a b l) (ax : ent a X F) (bu : ent b U F) : ent X U h := by
  refine (act.2.2 X U).mpr ⟨emb.1.function.output_mem_of_pairMember ax,
    emb.1.function.output_mem_of_pairMember bu,?_⟩
  have read {a x} (ax : ent a x F) {c p s} (hc : M.mem c C) (key : KPair_d M c p s) :
      M.mem c x ↔ M.mem p a := by
    refine (((emb.2.1 a x).mp ax).2 c).trans
      ⟨?_,fun ha => ⟨hc,Insertion.proper Z hc,p,(proj c p).mpr ⟨hc,s,key⟩,ha⟩⟩
    rintro ⟨_,_,q,cq,qa⟩
    obtain_dep ⟨_,t,pair⟩ := (proj c q).mp cq
    exact (kpair_injective_l M pair key).1 ▸ qa
  rintro x y ⟨hx,hy,p,s,q,u,v,xp,yq,pq,_⟩
  exact (read bu hx xp).trans ((Forest.read_motion Z aut lift ab pq).trans (read ax hy yq).symm)

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate DiagonalLift_d / diagonalLift_m () bound in M using K₀ :=
  ⟪∀ B R b A T t W C S D V z g H,
    cond_order_sat_l(B,R,B) → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    factorNames_sat_l(B,R,A,T,t) → name_pool_sat_l(B,A,t,W) →
    two_step_sat_l(B,R,B,b,A,T,W,C,S) → cond_order_sat_l(C,S,C) →
    Forest.regular_sat_l(C,S,D,V,z) → aut_sat_l(B,R,B,g) → fibreAut_sat_l(B,R,A,T,H) →
    ∃ h, diagonal_sat_l(B,R,C,g,H,D,V,h) ∧ ∀ K L f F Y l,
      lift_sat_l(B,K,L,g,l) → embedding_sat_l(C,f,K,L,z,D,V,F,Y) →
      (∀ x p, entry_sat_l(x,p,f) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,p,s)) →
      ∀ a d X U, entry_sat_l(a,d,l) → entry_sat_l(a,X,F) → entry_sat_l(d,U,F) → entry_sat_l(X,U,h)⟫

include enum onto in
theoremₛ diagonalLift_in_model : DiagonalLift_d pairs := by
  intro B R b A T t W C S D V z g H ord top names pool step big reg aut motion
  obtain_dep ⟨h,act⟩ := diagonal_lift Z enum onto ord top names pool step aut motion big reg
  exact ⟨h,act,fun _ _ _ _ _ _ lift emb proj _ _ _ _ =>
    diagonal_on_first Z aut lift act emb proj⟩

def diagonalLift : Sentence := ⟨diagonalLift_m,diagonalLift_m_freeClosed⟩

theoremₛ derives_diagonalLift : Derives ZFC diagonalLift := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (diagonalLift_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (diagonalLift_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
