import MadBlockTest

/-! A countable seed and fresh finite blocks. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

/-- The countable seed prevents a finite maximal partition from
terminating the recursion at a countable stage. -/
structure Seed (I : kpair_convention_l.Interpretation M) (w S : M.Domain) : Prop where
  small : M.CardinalLessOrEqual I S w
  large : M.CardinalLessOrEqual I w S
  inf : ∀ a, M.mem a S → InfiniteReal_d M w a
  ad : ∀ a, M.mem a S → ∀ x, M.mem x S → MeetsInf_d M w a x → a = x

theoremₛ seed (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ S, Seed pairs w S := by
  obtain_dep ⟨B,_,fam⟩ := exists_mad Z hw power
  obtain_dep ⟨f,inj⟩ := fam.1
  obtainₛ S,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset S B := by
    intro a ha
    obtain_dep ⟨j,ja⟩ := (ran a).mp ha
    exact inj.1.output_mem_of_pairMember ja
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  refine ⟨S,small_range Z (hw.isOrdinal kp) refl inj.1.1 inj.1.2.1 ran,
    ⟨f,⟨inj.1.1,inj.1.2.1,?_⟩,inj.2⟩,fun a ha => fam.2.1 a (sub a ha),
    fun a ha x hx => fam.2.2.1 a (sub a ha) x (sub x hx)⟩
  intro j hj
  obtain_dep ⟨a,_,ja⟩ := inj.1.2.2 j hj
  exact ⟨a,(ran a).mpr ⟨j,ja⟩,ja⟩

theoremₛ reserve (hw : M.IsOmega w) (base : Seed pairs w S)
    (old : ∀ a, M.mem a S → ∀ x, M.mem x C → MeetsInf_d M w a x → a = x)
    (blocks : Space pairs w D) (sub : M.MemberSubset L C)
    (small : Finite_d pairs w L) (hi : M.mem i w) :
    ∃ s, M.mem s D ∧ Fresh_d M L i s := by
  obtain_dep ⟨k,hk,g,hg⟩ := small
  have avail : ∃ a, M.mem a S ∧ ¬ M.mem a L := by
    apply Classical.byContradiction
    intro none
    obtain_dep ⟨n,sn,hn⟩ := hw.1.2 k hk
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs
      (show M.MemberSubset S L from fun a ha => Classical.byContradiction fun no => none ⟨a,ha,no⟩)
    obtain_dep ⟨f,hf⟩ := base.large
    obtain_dep ⟨d,hd⟩ := ZF.exists_inclusionInjection zf pairs ((hw.isOrdinal kp).transitive.memberSubset hn)
    obtain_dep ⟨u,hu⟩ := ZF.exists_compositionInjection zf pairs hd hf
    obtain_dep ⟨v,hv⟩ := ZF.exists_compositionInjection zf pairs hu hj
    exact ZF.finite_ordinal_not_le_l pairs zf hw n hn k sn.predecessor_mem
      (ZF.exists_compositionInjection zf pairs hv hg)
  obtain_dep ⟨a,ha,al⟩ := avail
  obtain_dep ⟨m,ma,im,out⟩ := escape_tail Z hw (base.inf a ha) hk ⟨g,hg⟩
    (fun x hx meet => al ((old a ha x (sub x hx) meet).symm ▸ hx)) hi
  obtain_dep ⟨s,unit⟩ := KP.exists_singleton kp m
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 m ((base.inf a ha).1 m ma)
  have cut : M.MemberSubset s n := fun x hx => ((unit x).mp hx).symm ▸ sn.predecessor_mem
  refine ⟨s,(blocks s).mpr ⟨fun x hx => (hw.isOrdinal kp).transitive n hn x (cut x hx),
    n,hn,ZF.exists_inclusionInjection zf pairs cut⟩,⟨m,(unit m).mpr rfl⟩,?_⟩
  intro x hx
  have eq := (unit x).mp hx
  subst x
  exact ⟨im,out⟩

/-- Restrict any injection to a family with ranks below i. -/
theoremₛ rank_bound (inj : M.IsSetInjectionFromTo pairs e X B) (sub : M.MemberSubset Y X)
    (early : ∀ a, M.mem a Y → Early_d M e i a) :
    M.CardinalLessOrEqual pairs Y i := by
  obtainₛ g,rest := ⟪e ↾ Y⟫ using pairs
  refine ⟨g,⟨rest.isSetFunction inj.1.1,rest.isDomainOf inj.1.2.1 sub,?_⟩,?_⟩
  · intro a ha
    obtain_dep ⟨j,hj,aj⟩ := early a ha
    exact ⟨j,hj,(rest.2 a j).mpr ⟨ha,aj⟩⟩
  exact fun a b j u v => inj.2 a b j ((rest.2 a j).mp u).2 ((rest.2 b j).mp v).2

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
