import Formalizations.UniversalNull.ClassVoter
import Formalizations.UniversalNull.ConditionTrials

/-! Copy the entire trial bijectively, matching a prescribed finite
set of tests in the Boolean quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate CopiesTrial_d / copiesTrial_m (E f F P D T) in M using K₀ :=
  ⟪∃ h, Formula.satisfies_isBijectionFromTo_iff(h,D,T) ∧
    ∀ j k, entry_sat_l(j,k,h) → simulates_sat_l(E,f,F,P,j,k)⟫

set_predicate JointTail_d / jointTail_m (w H N f F P V) in M using K₀ :=
  ⟪∃ E, finite_sat_l(w,E) ∧ ∃ W ∈ H, ∀ D ∈ W, ∀ T ∈ N,
    CopiesTrial_d(E,f,F,P,D,T) → T ∈ V⟫
end

variable {Γ : M.Domain} (hw : M.IsOmega w) (alg : Birth.Algebra_d pairs A R o)
    (base : Base_d M A R o G) (locus : Locus_d pairs A R o U Q)
    (quot : Quotient_d M A R o B L Γ Q) (trace : TraceBase_d M B L Γ G)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (big : BooleanZF.Cba_d pairs C S z) (ff : fn f A C)
    (graph : ∀ x X, ent x X f ↔ M.mem x A ∧ Class_d M U Q x X)
    (pan : Panel_d pairs A R o J F) (all : Copies_d pairs w C S z K P)
variable (tr : Trials_d pairs w J I H) (focus : Focus_d M F R G H)
    (space : TrialSpace_d pairs w K N)

include hw alg base locus quot trace res reg big ff graph pan all tr focus space in
theoremₛ simultaneous (fe : fin E) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ∃ T, M.mem T N ∧ CopiesTrial_d pairs E f F P D T := by
  obtain ⟨p,pg,extend⟩ := finite_agreement Z hw alg base locus quot trace fe
  obtain ⟨W,wh,yes⟩ := focus _ pg
  refine ⟨W,wh,?_⟩
  intro D dw
  obtain ⟨dj,⟨l,hl,h,inj⟩,a,ad⟩ := tr.1 _ (tr.2.1.1 W wh _ dw)
  let ρ := (((((Definable.nilEnv w).push h).push P).push F).push f).push E
  let φ : BinarySchema 5 := {code := closedₛ[labelCopy_m_freeClosed] labelCopy_m}
  have read j k : φ.denote ρ j k ↔ LabelCopy_d M k j E f F P h :=
    readₛ labelCopy_sat_l M Z.1 ((ρ.push j).push k)
  obtain_dep ⟨g,fg,get⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := K) (by
    intro j jd
    obtain_dep ⟨i,il,ji⟩ := inj.1.2.2 j jd
    obtain_dep ⟨V,jv,pv⟩ := yes _ dw j jd
    have state : State_d pairs A R o V := by
      obtain ⟨_,_,_,st⟩ := pan
      exact st _ _ jv
    obtain_dep ⟨Y,yu,ok⟩ := extend V state pv
    obtain_dep ⟨k,hk,key⟩ := choose_copy Z hw alg locus res reg big ff graph pan all
      ((hw.isOrdinal kp).transitive _ hl _ il) ji jv yu ok
    exact ⟨k,hk,(read j k).mpr key⟩)
  have spec j k (jk : ent j k g) := (read _ _).mp (get j k jk)
  obtainₛ T,ran := ⟪ranₛ(g)⟫
  have tk : M.MemberSubset T K := by
    intro k hk
    obtain ⟨j,jk⟩ := (ran k).mp hk
    exact fg.output_mem_of_pairMember jk
  obtain ⟨b,_,ab⟩ := fg.2.2 _ ad
  refine ⟨T,(space T).mpr ⟨tk,⟨l,hl,CantorMass.trans Z (family_size Z fg ran) ⟨h,inj⟩⟩,
    b,(ran _).mpr ⟨a,ab⟩⟩,g,⟨⟨⟨fg.1,fg.2.1,?_⟩,?_⟩,?_⟩,fun j k jk => (spec j k jk).1⟩
  · intro j jd
    obtain ⟨k,_,jk⟩ := fg.2.2 j jd
    exact ⟨k,(ran k).mpr ⟨j,jk⟩,jk⟩
  · intro i j k ik jk
    obtain ⟨_,r,_,ir,kr⟩ := spec i k ik
    obtain ⟨_,s,_,js,ks⟩ := spec j k jk
    exact inj.2 _ _ _ ir ((kpair_injective_l M ks kr).1 ▸ js)
  intro k hk
  obtain ⟨j,jk⟩ := (ran k).mp hk
  exact ⟨j,fg.input_mem_of_pairMember jk,jk⟩

theoremₛ copies_less (copy : CopiesTrial_d pairs E f F P D T)
    (sub : M.MemberSubset X E) : CopiesTrial_d pairs X f F P D T := by
  obtain ⟨g,bj,go⟩ := copy
  exact ⟨g,bj,fun j k jk x h => go j k jk x (sub x h)⟩

theoremₛ class_filter (hw : M.IsOmega w) (space : TrialSpace_d pairs w K N)
    (tr : Trials_d pairs w J I H)
    (ready : ∀ E, fin E → ∃ W, M.mem W H ∧
        ∀ D, M.mem D W → ∃ T, M.mem T N ∧ CopiesTrial_d pairs E f F P D T) :
    ∃ O, Trials_d pairs w K N O ∧
      ∀ Y, M.mem Y O ↔ M.MemberSubset Y N ∧ JointTail_d pairs w H N f F P Y := by
  obtainₛ O,cut := ⟪V ∈ 𝒫(N) | jointTail_sat_l(w,H,N,f,F,P,V)⟫ using pairs
  refine ⟨O,⟨fun T h => (space T).mp h,⟨fun _ h => ((cut _).mp h).1,?_,?_,?_⟩,?_⟩,cut⟩
  · exact (cut N).mpr ⟨fun _ h => h,_,(0 : Mesh Z hw).small,I,tr.2.1.2.1,fun _ _ _ h _ => h⟩
  · intro X Y xo xy yn
    obtain ⟨_,E,fe,W,wh,go⟩ := (cut _).mp xo
    exact (cut _).mpr ⟨yn,E,fe,W,wh,fun D dw T tn c => xy T (go D dw T tn c)⟩
  · intro X Y xo yo
    obtain ⟨xn,E,fe,U,uh,l⟩ := (cut _).mp xo
    obtain ⟨_,G,fg,V,vh,r⟩ := (cut _).mp yo
    obtain ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 _ _ uh vh
    obtainₛ L,un := ⟪E ∪ G⟫
    obtainₛ B,meet := ⟪T ∈ X | T ∈ Y⟫
    refine ⟨B,(cut B).mpr ⟨fun _ h => xn _ ((meet _).mp h).1,
      L,ZF.finite_union_l pairs zf hw fe fg un,W,wh,?_⟩,
      fun _ h => ((meet _).mp h).1,fun _ h => ((meet _).mp h).2⟩
    intro D dw T tn c
    exact (meet _).mpr ⟨l D (wu _ dw) T tn (copies_less Z c (fun x h => (un x).mpr (.inl h))),
      r D (wv _ dw) T tn (copies_less Z c (fun x h => (un x).mpr (.inr h)))⟩
  intro X xo
  obtain ⟨_,E,fe,U,uh,l⟩ := (cut _).mp xo
  obtain ⟨V,vh,r⟩ := ready _ fe
  obtain ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 _ _ uh vh
  obtain ⟨D,dw⟩ := tr.2.2 W wh
  obtain ⟨T,tn,c⟩ := r D (wv _ dw)
  exact ⟨T,l D (wu _ dw) T tn c⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
