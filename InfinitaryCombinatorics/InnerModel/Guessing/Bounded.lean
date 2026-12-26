import InfinitaryCombinatorics.InnerModel.Guessing.Countable
import InfinitaryCombinatorics.InnerModel.PowerBound

/-! # Countable covers on every proper initial segment

Pull back actual families along internal injections. The successor jump
on the smaller cardinal still fits in the original cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w κ ν θ X : M.Domain}

theoremₛ pull_blocks (wo : M.IsOrdinal w) (ord : M.IsOrdinal θ) (le : M.CardinalLessOrEqual I X ν)
    (cover : Blocks I ν w θ) : Blocks I X w θ := by
  obtain_dep ⟨g,inj⟩ := le
  obtain_dep ⟨P,size,small,cov⟩ := cover
  let φ : BinarySchema 3 :=
    ⟨closedₛ slice_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases g (fun _ => w)), fun _ => X⟩
  have read a B : φ.denote ρ a B ↔ Slice I X g w a B := readₛ slice_sat_l I Z.1 ..
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l I C φ ρ P (by
    intro a ap
    obtain_dep ⟨B,bx,ba,all⟩ := dj_piece_l Z inj a
    exact ⟨B,(read a B).mpr ⟨bx,transLE C ba (small a ap).2,all⟩⟩)
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  refine ⟨R,ZF.range_size_l I Z ord size fn ran,?_,?_⟩
  · intro B m
    obtain_dep ⟨a,e⟩ := (ran B).mp m
    have cut := (read a B).mp (pick a B e)
    exact ⟨cut.1,cut.2.1⟩
  intro Y yx hy
  obtainₛ p, part := ⟪g ↾ Y⟫ using I via Z
  have pn := part.isSetFunctionFromTo inj.1 yx
  obtainₛ S, image := ⟪ranₛ(p)⟫ via Z, pn
  have sv : M.MemberSubset S ν := fun i m =>
    ((image i).mp m).elim fun _ e => pn.output_mem_of_pairMember e
  obtain_dep ⟨a,ap,sa⟩ := cov S sv (ZF.range_size_l I Z wo hy pn image)
  obtain_dep ⟨B,_,e⟩ := fn.2.2 a ap
  refine ⟨B,(ran B).mpr ⟨a,e⟩,?_⟩
  intro x xy
  obtain_dep ⟨i,_,xi⟩ := pn.2.2 x xy
  exact ((read a B).mp (pick a B e)).2.2 x i
    ((part.2 _ _).mp xi).2 (sa i ((image i).mpr ⟨x,xi⟩))

theoremₛ blocks_below (law : CountableLaw I) (hw : M.IsOmega w)
    (ck : M.IsUncountableCardinal I w κ) {α : M.Domain} (ak : M.mem α κ) :
    Blocks I α w κ := by
  obtain_dep ⟨r,rk,inf,ar,_⟩ := ZF.common_cardinal_l I Z ck.1.1 ck.2 ak ak
  refine pull_blocks C (hw.isOrdinal k) ck.1.1 ar ?_
  have raise (b) (bk : M.MemberSubset b κ) (cov : Blocks I r w b) : Blocks I r w κ := by
    obtain_dep ⟨P,size,blocks⟩ := cov
    exact ⟨P,transLE C size (ZF.exists_inclusionInjection Z I bk),blocks⟩
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) inf.1.1 with eq | wr | rw
  · subst r
    obtainₛ P, one := ⟪{w}⟫ via Z
    refine ⟨P,singletonBound C one ck.2,?_,fun Y sub _ => ⟨w,(one w).mpr rfl,sub⟩⟩
    intro Y yp
    obtain rfl := (one Y).mp yp
    exact ⟨fun _ m => m,inf.2⟩
  · have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
    obtain_dep ⟨d,cf⟩ := ZF.cofinality_exists_l I Z lim
    obtain_dep ⟨t,next⟩ := ZF.exists_hartogsNumber Z I r
    have bounds := law w r d t hw ⟨inf.1,wr⟩ cf next
    by_cases high : M.mem w d
    · exact raise r (ck.1.1.transitive r rk) (bounds.2 high).1
    have dw : M.MemberSubset d w := by
      rcases KP.ordinal_trichotomy_l k cf.1.1 (hw.isOrdinal k) with e | m | m
      · exact e ▸ fun _ h => h
      · exact (hw.isOrdinal k).transitive d m
      exact (high m).elim
    have tk : M.MemberSubset t κ := by
      rcases KP.ordinal_trichotomy_l k next.1 ck.1.1 with e | m | m
      · exact e ▸ fun _ h => h
      · exact ck.1.1.transitive t m
      exact (ZF.cardinal_not_le_member_l I Z ck.1 rk ((next.2 _ ck.1.1).mp m)).elim
    exact raise t tk (bounds.1 dw).1
  exact (ZF.cardinal_not_le_member_l I Z (ZF.omega_cardinal_l I Z hw) rw inf.2).elim

end InfinitaryCombinatorics.DoddJensen.Guessing
