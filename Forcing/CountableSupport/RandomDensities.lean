import RandomFrontMeet

/-! Every table of the hull has its dense sets of digit decisions in the same hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q

variable (M : Structure.{u}) in
set_predicate Decide_d / decide_m (w A a Y) in M :=
  ⟪∃ F i, kpair_sat_l(a,F,i) ∧
    ∀ d, d ∈ Y ↔ d ∈ A ∧ ∃ v ∈ w, Bounding.mark_sat_l(F,i,v,d)⟫

theoremₛ digits (bank : Stock_d M w A T Q) :
    OnHulls pairs w (fun N => ∀ F, M.mem F Q → M.mem F N → ∀ i, M.mem i w →
      ∃ Y, M.mem Y N ∧ Dense_set_d M A T A Y ∧ ∀ d, M.mem d Y →
        ∃ v, Bounding.Mark_d M F i v d) := by
  obtainₛ W,rect := ⟪Q × w⟫ using pairs
  let ρ := ((Definable.nilEnv w).push w).push A
  let φ : BinarySchema 2 := {
    code := closedₛ decide_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a Y : φ.denote ρ a Y ↔ Decide_d M w A a Y :=
    readₛ decide_sat_l M Z.1 ((ρ.push a).push Y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,pick⟩ := select_class Z φ ρ _ rel W (by
    intro a ha
    obtain_dep ⟨F,_,i,_,code⟩ := (rect a).mp ha
    obtainₛ Y,cut := ⟪d ∈ A | ∃ v ∈ w, Bounding.mark_sat_l(F,i,v,d)⟫
    exact ⟨Y,F,i,code,cut⟩)
  refine ⟨f,?_⟩
  intro χ I N hull wn fn F fq hf i hi
  obtain_dep ⟨a,code⟩ := (pairs).total F i
  obtain_dep ⟨Y,yn,H,n,c,cut⟩ := pick.lookup Z hull fn
    (hull_pair Z hull hf (hull_nat Z hull wn _ hi) code) ((rect a).mpr ⟨F,fq,i,hi,code⟩)
  obtain ⟨eh,en⟩ := kpair_injective_l M c code
  subst H n
  have nz d (hd : M.mem d A) : d ≠ A := fun e => KP.mem_irrefl_d kp A (e ▸ hd)
  refine ⟨Y,yn,⟨fun d h => ⟨((cut d).mp h).1,nz d ((cut d).mp h).1⟩,?_⟩,?_⟩
  · intro r hr _
    obtain_dep ⟨q,hq,qr,m⟩ := ((bank F).mp fq).2.1 r hr i hi
    exact ⟨q,⟨hq,nz q hq,qr⟩,(cut q).mpr ⟨hq,m⟩⟩
  intro d hd
  obtain_dep ⟨_,v,_,e⟩ := (cut d).mp hd
  exact ⟨v,e⟩

structure Ready (M : Structure.{u}) (w S A T Q N : M.Domain) : Prop where
  pos : M.mem A N
  digit : ∀ F, M.mem F Q → M.mem F N → ∀ i, M.mem i w →
    ∃ Y, M.mem Y N ∧ Dense_set_d M A T A Y ∧ ∀ d, M.mem d Y →
      ∃ v, Bounding.Mark_d M F i v d
  cover : ∀ t q Y, M.mem t S → M.mem q A → M.MemberSubset Y A → M.mem q N → M.mem Y N →
    (∃ d, Laver.Covers_d M A t q Y d) → ∃ d, M.mem d N ∧ Laver.Covers_d M A t q Y d

theoremₛ ready (hw : M.IsOmega w) (m : aux) (bank : Stock_d M w A T Q) :
    OnHulls pairs w (Ready M w S A T Q) := by
  have small := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
    (fun _ h => h)) m.1
  obtain_dep ⟨C,law⟩ := OnHulls.both Z (digits Z bank) (cover_in Z w S A)
  obtain_dep ⟨b,k⟩ := (pairs).total A S
  obtain_dep ⟨a,c⟩ := (pairs).total b C
  refine ⟨a,?_⟩
  intro χ I N hull wn hn
  obtain ⟨bn,cn⟩ := hull_coords Z hull hn c
  obtain ⟨an,sn⟩ := hull_coords Z hull bn k
  obtain ⟨dig,cov⟩ := law χ I N hull wn cn
  exact ⟨an,dig,fun t q Y ts qa ya =>
    cov t q Y ts qa ya (hull_countable Z hull wn sn small t ts)⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
