import Formalizations.UniversalNull.KeyTapes
import Formalizations.UniversalNull.OmittedBits
import Formalizations.UniversalNull.LaneKey

/-! On tape c skip exactly the unary key c, including its terminating zero. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable (small : fin Ω) (subΩ : M.MemberSubset Ω w) (idx : TapeIndex_d M w Ω Ω₀)
local_alias "bit" => fun c i j => Bit_d M Ω₀ c i w j
local_alias "sum" => M.IsOrdinalAddition pairs

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate KeyShift_d / keyShift_m (w Ω Ω₀ g) in M using Λ :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(g,w,w) ∧
    ∀ c ∈ Ω, ∀ i ∈ w, ∀ a, Prefix.bit_sat_l(Ω₀,c,i,w,a) →
      ∀ n ∈ w, Formula.satisfies_isSuccessor_iff(n,c) →
      ∀ j, Formula.satisfies_isOrdinalAddition_iff(j,n,i) → ∀ b, Prefix.bit_sat_l(Ω₀,c,j,w,b) →
      entry_sat_l(a,b,g)⟫

include hw subΩ idx in
theoremₛ key_shift : ∃ g, KeyShift_d pairs w Ω Ω₀ g := by
  have wo := hw.isOrdinal kp
  obtainₛ g,ff,read := ⟪a ∈ w ↦ b ∈ w | ∃ c ∈ Ω, ∃ i ∈ w, ∃ n ∈ w, ∃ j,
    Prefix.bit_sat_l(Ω₀,c,i,w,a) ∧ Formula.satisfies_isSuccessor_iff(n,c) ∧
    Formula.satisfies_isOrdinalAddition_iff(j,n,i) ∧ Prefix.bit_sat_l(Ω₀,c,j,w,b)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨c,hc,i,hi,ia⟩ := idx.2.2.2 _ ha
    obtain_dep ⟨n,sn,hn⟩ := hw.1.2 _ (subΩ _ hc)
    obtain_dep ⟨j,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    obtain_dep ⟨b,_,jb⟩ := idx.1 _ hc _ (ZF.ordinalAddition_mem_omega zf pairs hw hn hi add)
    exact ⟨b,c,hc,i,hi,n,hn,j,ia,sn,add,jb⟩
  case unique =>
    rintro a _ b d ⟨c,_,i,hi,n,_,j,ia,sn,add,jb⟩ ⟨c',_,i',_,n',_,j',ia',sn',add',jd⟩
    obtain ⟨rfl,rfl⟩ := idx.2.2.1 _ _ _ _ _ ia ia'
    have eq := Z.1.eq_of_same_members n n' (fun t => (sn t).trans (sn' t).symm)
    subst n'
    obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    have jj := (uniq j add).trans (uniq j' add').symm
    subst j'
    exact idx.2.1 _ _ _ _ jb jd
  case bound =>
    rintro _ b _ ⟨c,hc,i,hi,n,hn,j,_,_,add,jb⟩
    obtain_dep ⟨d,hd,jd⟩ := idx.1 _ hc _ (ZF.ordinalAddition_mem_omega zf pairs hw hn hi add)
    exact idx.2.1 _ _ _ _ jd jb ▸ hd
  refine ⟨g,⟨ff,?_⟩,?_⟩
  · intro a d b ab db
    obtain_dep ⟨_,c,_,i,hi,n,hn,j,ia,sn,add,jb⟩ := (read _ _).mp ab
    obtain_dep ⟨_,c',_,i',hi',n',_,j',id',sn',add',jb'⟩ := (read _ _).mp db
    obtain ⟨rfl,rfl⟩ := idx.2.2.1 _ _ _ _ _ jb jb'
    have eq := Z.1.eq_of_same_members n n' (fun t => (sn t).trans (sn' t).symm)
    subst n'
    have ii := ZF.ordinalAddition_right_injective zf pairs (wo.mem hn) (wo.mem hi) (wo.mem hi') add add'
    subst i'
    exact idx.2.1 _ _ _ _ ia id'
  intro c hc i hi a ia n hn sn j add b jb
  obtain_dep ⟨t,ht,it⟩ := idx.1 _ hc _ hi
  exact (read _ _).mpr ⟨idx.2.1 _ _ _ _ it ia ▸ ht,c,hc,i,hi,n,hn,j,ia,sn,add,jb⟩

variable (shift : KeyShift_d pairs w Ω Ω₀ g)
include hw subΩ idx shift in
theoremₛ omitted_iff (hc : M.mem c Ω) (hn : M.mem n w) (sn : M.SuccessorOf n c)
    (hj : M.mem j w) (jb : bit c j b) :
    (¬ ∃ a, ent a b g) ↔ M.mem j n := by
  constructor
  · intro no
    by_contra out
    obtain_dep ⟨i,hi,add⟩ := offset Z hw hn hj out
    obtain_dep ⟨a,_,ia⟩ := idx.1 _ hc _ hi
    exact no ⟨a,shift.2 _ hc _ hi _ ia _ hn sn _ add _ jb⟩
  rintro jn ⟨a,ab⟩
  obtain_dep ⟨d,hd,i,hi,ia⟩ := idx.2.2.2 _ (shift.1.1.input_mem_of_pairMember ab)
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 _ (subΩ _ hd)
  obtain_dep ⟨k,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs m ((hw.isOrdinal kp).mem hi)
  obtain_dep ⟨t,_,kt⟩ := idx.1 _ hd _ (ZF.ordinalAddition_mem_omega zf pairs hw hm hi add)
  have eq := shift.1.1.1.2 _ _ _ (shift.2 _ hd _ hi _ ia _ hm sm _ add _ kt) ab
  subst t
  obtain ⟨rfl,rfl⟩ := idx.2.2.1 _ _ _ _ _ kt jb
  have mn := Z.1.eq_of_same_members m n (fun t => (sm t).trans (sn t).symm)
  exact outside Z hw hm hi add (mn.symm ▸ jn)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
