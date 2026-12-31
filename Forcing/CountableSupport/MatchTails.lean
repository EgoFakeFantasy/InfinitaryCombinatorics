import MatchCodes
import DenseMinima

/-! Pseudointersections of the internal cofinal-agreement trials. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory.Pseudo
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
variable {o : M.Domain}

def Tail (M : Structure.{u}) (w o J F X : M.Domain) : Prop :=
  ∀ f, M.mem f F → ∀ k, M.mem k w → ∃ i, M.mem i w ∧
    ∀ j, M.mem j X → M.mem i j → Trial_d M w o J f k j

theoremₛ centered_infinite (hw : M.IsOmega w) (center : Fi_free_centered_d pairs w w U)
    (ha : M.mem A U) (sub : M.MemberSubset A w) : Sp_inf_d pairs w A := by
  obtain_dep ⟨z,empty,_⟩ := hw.1.1
  obtain_dep ⟨H,ins⟩ := KP.exists_insert kp z A
  have eq x (hx : M.mem x H) := ((ins x).mp hx).resolve_left (empty x)
  refine ⟨sub,center A ⟨H,fun x hx => (eq x hx).symm ▸ ha,
    ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) ins,?_⟩⟩
  exact fun x => ⟨fun hx => ⟨sub x hx,fun y hy => (eq y hy).symm ▸ hx⟩,
    fun h => h.2 A ((ins A).mpr (.inr rfl))⟩

/-- A family of size κ gives κ many trials including every cutoff.
For κ below 𝔭 take one pseudointersection, then discard a separate
finite error for each demand. -/
theoremₛ tails (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (empty : ∀ x, ¬ M.mem x o) (ho : M.mem o w) (plan : Schedule pairs w S J)
    (pn : Characteristics.PAt_d pairs w p) (inf : M.IsInfiniteCardinal pairs w κ)
    (lt : M.mem κ p) (cap : M.CardinalLessOrEqual pairs F κ)
    (family : ∀ f, M.mem f F → M.IsSetFunctionFromTo pairs f w w) :
    ∃ X, Sp_inf_d pairs w X ∧ Tail M w o J F X := by
  obtainₛ W,prod := ⟪F × w⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw inf cap inf.2 prod
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtainₛ G,fn,law := ⟪v ∈ W ↦ A ∈ P |
    ∀ f k, kpair_sat_l(v,f,k) → trials_sat_l(w,o,J,f,k,A)⟫ using pairs
  case total =>
    intro v hv
    obtain_dep ⟨f,_,k,_,fk⟩ := (prod v).mp hv
    obtainₛ A,test := ⟪j ∈ w | trial_sat_l(w,o,J,f,k,j)⟫
    refine ⟨A,fun x i xi => ?_⟩
    obtain ⟨rfl,rfl⟩ := pairs.injective fk xi
    exact test
  case unique =>
    intro v hv A B one two
    obtain_dep ⟨f,_,k,_,fk⟩ := (prod v).mp hv
    exact Z.1.eq_of_same_members A B (fun j => (one f k fk j).trans (two f k fk j).symm)
  case bound =>
    intro v A hv one
    obtain_dep ⟨f,_,k,_,fk⟩ := (prod v).mp hv
    exact (py A).mpr (fun j hj => ((one f k fk j).mp hj).1)
  obtainₛ U,ran := ⟪ranₛ(G)⟫
  have center : Fi_free_centered_d pairs w w U := by
    apply trials_centered Z hw space empty ho plan
    intro A ha
    obtain_dep ⟨v,va⟩ := (ran A).mp ha
    obtain ⟨hv,h⟩ := (law v A).mp va
    obtain_dep ⟨f,hf,k,hk,fk⟩ := (prod v).mp hv
    exact ⟨f,k,family f hf,hk,h f k fk⟩
  have some : ∃ X, Sp_pseudo_d pairs w U X := by
    apply Classical.byContradiction
    intro no
    apply pn.2.2 κ lt U (small_range Z inf.1.1 size fn.1 fn.2.1 ran)
    refine ⟨fun A ha => ?_,center,no⟩
    obtain_dep ⟨v,va⟩ := (ran A).mp ha
    exact centered_infinite Z hw center ha ((py A).mp (fn.output_mem_of_pairMember va))
  obtain_dep ⟨X,big,all⟩ := some
  refine ⟨X,big,?_⟩
  intro f hf k hk
  obtain_dep ⟨v,fk⟩ := (pairs).total f k
  obtain_dep ⟨A,va⟩ := (fn.2.1 v).mp ((prod v).mpr ⟨f,hf,k,hk,fk⟩)
  obtain_dep ⟨i,hi,tail⟩ := (fe_subset_tail_l pairs zf hw big.1).mp (all A ((ran A).mpr ⟨v,va⟩))
  refine ⟨i,hi,fun j hj ij => ?_⟩
  have notin : ¬ M.mem j i := fun ji =>
    KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive j ji i ij)
  exact ((((law v A).mp va).2 f k fk j).mp (tail j hj notin)).2

end BaireCategory.Pseudo

end InfinitaryCombinatorics.CountableSupport
