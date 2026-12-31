import CategoryResponse
import EventualNumbers
import CategoryExistence

/-! The cofinality identity for category, including the upper bound. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open YesMetaZFC.SetTheory.Combinatorics

variable (M : Structure.{u}) in
private set_predicate PatternPair_d / patternPair_m (w N J v X) in M :=
  ⟪∀ p g, kpair_sat_l(v,p,g) → exceptions_sat_l(w,N,J,p,g,X)⟫

/-- Use every pair from a nonmeager set and a dominating family. -/
theoremₛ product_base (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (inf : M.IsInfiniteCardinal pairs w k) (pos : Positive_d M w S N P)
    (dom : Values.DomFamily_d pairs w D) (ps : M.CardinalLessOrEqual pairs P k)
    (ds : M.CardinalLessOrEqual pairs D k) :
    ∃ A, M.CardinalLessOrEqual pairs A k ∧ Base_d M w S N A := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  obtainₛ W,prod := ⟪P × D⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw inf ps ds prod
  obtain_dep ⟨T,mem⟩ := ideal Z w S N
  let ρ := (((Definable.nilEnv w).push w).push N).push J
  let φ : BinarySchema 3 := {
    code := closedₛ patternPair_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel v X : φ.denote ρ v X ↔ PatternPair_d M w N J v X :=
    readₛ patternPair_sat_l M Z.1 ((ρ.push v).push X)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := T) (by
    intro v hv
    obtain_dep ⟨p,hp,g,hg,pg⟩ := (prod v).mp hv
    obtain_dep ⟨X,hx,test⟩ := exceptional_set Z hw space plan (pos.1 p hp)
      ((space.2 g).mpr (dom.1 g hg))
    refine ⟨X,(mem X).mpr hx,(rel v X).mpr ?_⟩
    intro q h qh
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pg qh
    exact test)
  obtainₛ A,ran := ⟪ranₛ(F)⟫
  refine ⟨A,small_range Z inf.1.1 size fn.1 fn.2.1 ran,?_,?_⟩
  · intro X hx
    obtain_dep ⟨v,vx⟩ := (ran X).mp hx
    exact (mem X).mp (fn.output_mem_of_pairMember vx)
  intro X hx
  obtain_dep ⟨B,hb,answer⟩ := respond Z hw space plan hx
  have hit : ∃ p, M.mem p P ∧ ¬ M.mem p B := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨R,dense,miss⟩ := hb.2
    exact pos.2 ⟨R,dense,fun p hp => miss p
      (Classical.byContradiction fun inside => no ⟨p,hp,inside⟩)⟩
  obtain_dep ⟨p,hp,out⟩ := hit
  obtain_dep ⟨h,hh,ok⟩ := answer p (pos.1 p hp) out
  obtain_dep ⟨g,hg,le⟩ := dom.2 h ((space.2 h).mp hh)
  obtain_dep ⟨v,pg⟩ := (pairs).total p g
  obtain_dep ⟨Y,vy⟩ := (fn.2.1 v).mp ((prod v).mpr ⟨p,hp,g,hg,pg⟩)
  exact ⟨Y,(ran Y).mpr ⟨v,vy⟩,ok g ((space.2 g).mpr (dom.1 g hg)) le Y
    ((rel v Y).mp (law v Y vy) p g pg)⟩

theoremₛ cof_eq_max (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (cof : Cof_d pairs w S N l) (dn : Values.DomLeast_d pairs w d)
    (non : Non_d pairs w S N n) :
    (d = l ∨ M.mem d l) ∧ (n = l ∨ M.mem n l) ∧ (d = l ∨ n = l) := by
  have dl := d_le_cof Z hw space dn cof
  have nl := non_le_cof Z hw space non cof
  refine ⟨dl,nl,?_⟩
  rcases dl with eq | dl
  · exact .inl eq
  rcases nl with eq | nl
  · exact .inr eq
  obtain_dep ⟨P,⟨p,hp⟩,pos⟩ := non.2.1
  obtain_dep ⟨D,⟨q,hq⟩,dom⟩ := dn.2.1
  have wd := ev_d_gt_omega_l pairs zf hw space.2 dn.1
    ((Characteristics.d_number Z hw space.2 d).mp dn).2
  have no k (card : M.IsCardinal pairs k) (kl : M.mem k l)
      (nk : M.MemberSubset n k) (dk : M.MemberSubset d k) : False := by
    obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs nk
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs dk
    have inf : M.IsInfiniteCardinal pairs w k :=
      ⟨card,ZF.exists_inclusionInjection zf pairs (card.1.transitive.memberSubset (dk w wd))⟩
    obtain_dep ⟨A,size,base⟩ := product_base Z hw space inf pos dom
      (ZF.exists_compositionInjection zf pairs hp hi) (ZF.exists_compositionInjection zf pairs hq hj)
    exact cof.2.2 k kl A size base
  rcases KP.ordinal_trichotomy_l kp dn.1.1 non.1.1 with eq | lt | gt
  · subst n
    exact (no d dn.1 dl (fun _ h => h) (fun _ h => h)).elim
  · exact (no n non.1 nl (fun _ h => h) (non.1.1.transitive.memberSubset lt)).elim
  exact (no d dn.1 dl (dn.1.1.transitive.memberSubset gt) (fun _ h => h)).elim

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
