import Formalizations.UniversalNull.CarryPattern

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
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh

variable (M : Structure.{u}) in
set_predicate MirrorVote_d / mirrorVote_m (k j E f F P h) bound in M :=
  ⟪simulates_sat_l(E,f,P,F,k,j) ∧ ∃ i T, entry_sat_l(j,i,h) ∧ kpair_sat_l(k,i,T)⟫

include hw in
theoremₛ clone_pattern (pan : Panel_d pairs A R o J F) (all : Samples.Copies_d pairs w B S z K P)
    (space : TrialSpace_d pairs w K N)
    (lift : ∀ U, State_d pairs A R o U → ∃ H, State_d pairs B S z H ∧
      ∀ X Y, ent X Y f → (M.mem X H ↔ M.mem Y U))
    (dj : M.MemberSubset D J) (fd : fin D) (inh : ∃ j, M.mem j D) (E : M.Domain) :
    ∃ T, M.mem T N ∧ CopiesTrial_d pairs E f P F T D := by
  obtain_dep ⟨l,hl,h,inj⟩ := fd
  let ρ := (((((Definable.nilEnv w).push h).push P).push F).push f).push E
  let φ : BinarySchema 5 := {code := closedₛ[mirrorVote_m_freeClosed] mirrorVote_m}
  have read j k : φ.denote ρ j k ↔ MirrorVote_d M k j E f F P h :=
    readₛ mirrorVote_sat_l M Z.1 ((ρ.push j).push k)
  obtain_dep ⟨g,fg,get⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := K) (by
    intro j jd
    obtain_dep ⟨i,il,ji⟩ := inj.1.2.2 j jd
    have copy := pan
    obtain_dep ⟨_,_,ff,st⟩ := copy
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ (dj _ jd)
    obtain_dep ⟨H,sh,keep⟩ := lift _ (st _ _ ju)
    obtain_dep ⟨k,key⟩ := (pairs).total i H
    obtain ⟨hk,kh⟩ := all.2 _ ((hw.isOrdinal kp).transitive _ hl _ il) _ sh _ key
    refine ⟨k,hk,(read _ _).mpr ⟨?_,i,H,ji,key⟩⟩
    intro X _ Y xy
    rw [vote_at Z all.1 kh,vote_at Z pan ju]
    exact keep _ _ xy)
  have spec j k (jk : ent j k g) := (read _ _).mp (get _ _ jk)
  obtainₛ T,ran := ⟪ranₛ(g)⟫ via fg.1,fg.2.1
  have bj : M.IsSetBijectionFromTo pairs g D T := by
    refine ⟨⟨⟨fg.1,fg.2.1,?_⟩,?_⟩,?_⟩
    · intro j jd
      obtain_dep ⟨k,_,jk⟩ := fg.2.2 _ jd
      exact ⟨k,(ran _).mpr ⟨j,jk⟩,jk⟩
    · intro i j k ik jk
      obtain_dep ⟨_,r,_,ir,kr⟩ := spec _ _ ik
      obtain_dep ⟨_,s,_,js,ks⟩ := spec _ _ jk
      exact inj.2 _ _ _ ir ((kpair_injective_l M ks kr).1 ▸ js)
    intro k hk
    obtain_dep ⟨j,jk⟩ := (ran _).mp hk
    exact ⟨j,fg.input_mem_of_pairMember jk,jk⟩
  obtainₛ v,inv,rev := ⟪invₛ(g)⟫ via bj
  obtain_dep ⟨a,ad⟩ := inh
  obtain_dep ⟨b,_,ab⟩ := fg.2.2 _ ad
  refine ⟨T,(space _).mpr ⟨?_,⟨l,hl,CantorMass.trans Z ⟨v,inv.1⟩ ⟨h,inj⟩⟩,
    b,(ran _).mpr ⟨a,ab⟩⟩,v,inv,fun _ _ kj => (spec _ _ ((rev _ _).mp kj)).1⟩
  intro k hk
  obtain_dep ⟨j,jk⟩ := (ran _).mp hk
  exact fg.output_mem_of_pairMember jk

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
