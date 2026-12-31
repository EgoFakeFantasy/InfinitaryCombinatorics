import YesMetaZFC.SetTheory.Boolean.OrderIsomorphism
import Formalizations.UniversalNull.SaturatedFamily
import Formalizations.UniversalNull.BirthProduct

/-! Both translates in the reverse construction preserve the Boolean
operations. Only the common factor needs to be fixed pointwise. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

theoremₛ count_translates (small : M.CardinalLessOrEqual pairs G w)
    (family : ∀ f, M.mem f F → ∃ g, M.mem g G ∧ Translate_d pairs A B g T f) :
    M.CardinalLessOrEqual pairs F w := by
  let η := (((Definable.nilEnv w).push A).push B).push T
  let φ : BinarySchema 3 := {
    code := closedₛ translate_m (.bound 4) (.bound 3) .newest (.bound 2) (.bound 1) }
  have spec f g : φ.denote η f g ↔ Translate_d pairs A B g T f :=
    readₛ translate_sat_l pairs Z.1 ((η.push f).push g) (.bound 4) (.bound 3)
      .newest (.bound 2) (.bound 1)
  obtain_dep ⟨r,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := F) (Y := G) (by
    intro f hf
    obtain_dep ⟨g,hg,tr⟩ := family f hf
    exact ⟨g,hg,(spec f g).mpr tr⟩)
  apply CantorMass.trans Z _ small
  refine ⟨r,fn,?_⟩
  intro f h g fg hg
  have sub {x y} (xg : ent x g r) (yg : ent y g r) : M.MemberSubset x y := by
    have tx := (spec x g).mp (law x g xg)
    have ty := (spec y g).mp (law y g yg)
    intro v hv
    obtain_dep ⟨a,b,key⟩ := tx.1.1.1 v hv
    obtain_dep ⟨u,pair,uy⟩ := (ty.2 a b).mpr ((tx.2 a b).mp ⟨v,key,hv⟩)
    exact ((pairs).unique pair key) ▸ uy
  exact Z.1.eq_of_same_members f h fun _ => ⟨sub fg hg _,sub hg fg _⟩

theoremₛ auto_agrees (alg : BooleanZF.Cba_d pairs A R z)
    (act : Action_d pairs A R G U) (hg : M.mem g G) : Agreement_d pairs A R A R z U U g := by
  obtain ⟨bij,ord⟩ := act.1 g hg
  have hom := (alg.order_iso_l pairs alg.toBoolean_d bij
    (fun a b x y ax by' => (ord a b x y ax by').symm)).toBh_d
  have fixed u hu := ((act.2.2.2.2 u).mp hu).2 g hg
  exact ⟨hom.function,hom.zero,hom.meet,hom.neg,fixed,fixed⟩

theoremₛ compose_agrees (first : Agreement_d pairs A R B S z U U f)
    (second : Agreement_d pairs B S C J z U U g)
    (fn : M.IsSetFunctionFromTo pairs h A C) (follow : Follow_d M f g h) :
    Agreement_d pairs A R C J z U U h := by
  have fixed u hu := (follow u u).mpr ⟨u,first.2.2.2.2.2 u hu,second.2.2.2.2.2 u hu⟩
  refine ⟨fn,(follow z z).mpr ⟨z,first.2.1,second.2.1⟩,?_,?_,fixed,fixed⟩
  · intro a b c x y v ax by' cv meet
    obtain_dep ⟨i,ai,ix⟩ := (follow a x).mp ax
    obtain_dep ⟨j,bj,jy⟩ := (follow b y).mp by'
    obtain_dep ⟨k,ck,kv⟩ := (follow c v).mp cv
    exact second.2.2.1 i j k x y v ix jy kv (first.2.2.1 a b c i j k ai bj ck meet)
  intro a n x y ax ny neg
  obtain_dep ⟨i,ai,ix⟩ := (follow a x).mp ax
  obtain_dep ⟨j,nj,jy⟩ := (follow n y).mp ny
  exact second.2.2.2.1 i j x y ix jy (first.2.2.2.1 a n i j ai nj neg)

theoremₛ saturated_agrees (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (src : Action_d pairs A R G U)
    (tgt : Action_d pairs B S H U) (agree : Agreement_d pairs A R B S z Y U T)
    (family : ∀ f, M.mem f F → ∃ g, M.mem g G ∧ Translate_d pairs A B g T f)
    (sat : Saturation_d pairs A B F H L) (hh : M.mem h L) :
    Agreement_d pairs A R B S z U U h := by
  obtain_dep ⟨fn,f,hf,g,hg,follow⟩ := sat.1 h hh
  obtain_dep ⟨j,hj,tr⟩ := family f hf
  have mid : Agreement_d pairs A R B S z U U T :=
    ⟨agree.1,agree.2.1,agree.2.2.1,agree.2.2.2.1,agree.2.2.2.2.2,agree.2.2.2.2.2⟩
  exact compose_agrees Z (compose_agrees Z (auto_agrees Z left src hj) mid tr.1 tr.2)
    (auto_agrees Z right tgt hg) fn follow

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
