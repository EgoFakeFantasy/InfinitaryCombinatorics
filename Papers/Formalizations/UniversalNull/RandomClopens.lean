import Formalizations.UniversalNull.RandomRectCover

/-! The evaluation graph has all ground clopens as its domain. It
preserves finite covers and gives positive meets with cylinders. -/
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


section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ClopenMap_d / clopenMap_m (w P K z D V F L) in M using K₀ :=
  ⟪(∀ U, CantorMass.clopen_sat_l(w,P,U) → ∃ E ∈ D, entry_sat_l(U,E,L)) ∧
    (∀ U E, entry_sat_l(U,E,L) → CantorMass.clopen_sat_l(w,P,U) ∧ E ∈ D ∧
      (∀ E', entry_sat_l(U,E',L) → Formula.satisfies_extensionalEq_iff_eq(E,E')) ∧
      ((∃ x, x ∈ U) → ∀ X ∈ K, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) →
        ∀ Y m, entry_sat_l(X,Y,F) → BooleanZF.meet_sat_d(D,V,E,Y,m) →
        ¬ Formula.satisfies_extensionalEq_iff_eq(m,z)) ∧
      ∀ I, finite_sat_l(w,I) → (∀ X ∈ I, CantorMass.clopen_sat_l(w,P,X)) →
        (∀ a ∈ U, ∃ X ∈ I, a ∈ X) → ∀ Y ∈ D,
        (∀ X ∈ I, ∀ v, entry_sat_l(X,v,L) → entry_sat_l(v,Y,V)) → entry_sat_l(E,Y,V))⟫
end

variable (M : Structure.{u}) in
set_predicate Evaluates_d / evaluates_m (w P B R b A C D k L) in M :=
  ⟪check_sat_l(b,w,k) ∧ ∀ U E, entry_sat_l(U,E,L) ↔ CantorMass.clopen_sat_l(w,P,U) ∧
    ∃ u, check_sat_l(b,U,u) ∧ event_sat_l(B,R,A,C,D,k,u,E)⟫

theoremₛ clopen_map (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (ord : Cond_order_d M B R B)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (small : Forest.Regular_d M B R K H z) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z) (read : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (emb : Embedding_d pairs C f K H z D V F Y) :
    ∃ k L, Evaluates_d M w P B R b A C D k L ∧ ClopenMap_d pairs w P K z D V F L := by
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtainₛ Q,book := ⟪U ∈ 𝒫(P) | CantorMass.clopen_sat_l(w,P,U)⟫
  obtainₛ L,fn,graph := ⟪U ∈ Q ↦ E ∈ D | ∃ u, check_sat_l(b,U,u) ∧ event_sat_l(B,R,A,C,D,k,u,E)⟫ using pairs
  case total =>
    intro U _
    obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M zf hb U
    obtain_dep ⟨E,ev⟩ := event_exists Z B R A k u reg
    exact ⟨E,u,cu,ev⟩
  case unique =>
    rintro U _ _ _ ⟨u,cu,ev⟩ ⟨v,cv,ev'⟩
    obtain_dep ⟨l,_,_,uniq⟩ := zf_check_l M zf hb U
    have eq := (uniq u cu).trans (uniq v cv).symm
    subst v
    exact event_unique ev ev' Z.1
  case bound => exact fun _ _ _ ⟨_,_,ev⟩ => ev.1
  have val : Evaluates_d M w P B R b A C D k L := by
    refine ⟨ck,?_⟩
    intro U E
    exact (graph U E).trans (and_congr ((book U).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩) Iff.rfl)
  refine ⟨k,L,val,fun U cl => fn.2.2 U ((book U).mpr ⟨cl.1,cl⟩),?_⟩
  intro U E ue
  obtain_dep ⟨cl,u,cu,ev⟩ := (val.2 U E).mp ue
  obtain_dep ⟨l,_,nl,uniq⟩ := zf_check_l M zf hb U
  have nu : Name_d M B u := (uniq u cu).symm ▸ nl
  refine ⟨cl,ev.1,fun _ => fn.1.2 U E _ ue,?_,?_⟩
  · intro pos X _ ne Y m xy meet
    exact independent Z enum onto hw py ord hb top names pool step ck nk cu nu cl pos
      small reg alg read emb ev xy ne meet
  intro I fin fam cover Y hy upper
  apply event_cover Z enum onto hw py ord names step big ck cu reg ev fin fam cover hy
  exact fun X l v hi check event' =>
    upper X hi v ((val.2 X v).mpr ⟨fam X hi,l,check,event'⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
