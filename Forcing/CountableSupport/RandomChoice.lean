import RandomTollGame
import MillerTraceData

/-! Uniform hull selectors for the requests and for witnesses to dense barriers. -/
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
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S

theorem tag_in (hull : Hsub_d pairs w χ I N) (a : Tag_d M z t p h)
    (tn : M.mem t N) (pn : M.mem p N) (hn : M.mem h N) : M.mem z N := by
  obtain_dep ⟨y,zy,tp⟩ := a
  exact hull_pair Z hull (hull_pair Z hull tn pn tp) hn zy

theorem tag_from (hull : Hsub_d pairs w χ I N) (zn : M.mem z N)
    (a : Tag_d M z t p h) : M.mem t N ∧ M.mem p N ∧ M.mem h N := by
  obtain_dep ⟨y,zy,tp⟩ := a
  obtain ⟨yn,hn⟩ := hull_coords Z hull zn zy
  obtain ⟨tn,pn⟩ := hull_coords Z hull yn tp
  exact ⟨tn,pn,hn⟩

theoremₛ reflect_three {n} (φ : BinarySchema n) (ρ : Env M n)
    (rel : M.Domain → M.Domain → Prop) (read : ∀ a b, φ.denote ρ a b ↔ rel a b)
    (w X Y U : M.Domain) : OnHulls pairs w (fun N =>
      ∀ t p h a, M.mem t X → M.mem p Y → M.mem h U →
        M.mem t N → M.mem p N → M.mem h N → Tag_d M a t p h →
          (∃ b, rel a b) → ∃ b, M.mem b N ∧ rel a b) := by
  obtainₛ W,r := ⟪X × Y⟫ using pairs
  obtainₛ V,s := ⟪W × U⟫ using pairs
  obtain_dep ⟨f,fn,pick⟩ := select_partial Z φ ρ _ read V
  refine ⟨f,?_⟩
  intro χ I N hull _ hf t p h a tx py hu tn pn hn code exists'
  have an := tag_in Z hull code tn pn hn
  obtain_dep ⟨c,ca,cp⟩ := code
  obtain_dep ⟨b,ab,hb⟩ := pick a ((s a).mpr ⟨c,(r c).mpr ⟨t,tx,p,py,cp⟩,h,hu,ca⟩) exists'
  exact ⟨b,hull_lookup Z hull fn hf an ab,hb⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ask_d / ask_m (w S A B D a C) in M using I :=
  ⟪∃ z Y H U, tag_sat_l(a,z,Y,H) ∧ (∀ x, x ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(x,H)) ∧
    offers_sat_l(w,S,A,B,D,Y,U,z,C)⟫

theoremₛ ask_in (hw : M.IsOmega w) (req : Requests_d pairs w S A B T D Q G) :
    OnHulls pairs w (fun N => ∀ z Y H, M.mem z D → Dense_set_d M A T A Y → M.mem H Q →
      M.mem z N → M.mem Y N → M.mem H N →
      ∃ C U, M.mem C N ∧ ent z C G ∧ M.mem H U ∧ Offers_d pairs w S A B D Y U z C) := by
  let ρ := (((((Definable.nilEnv w).push w).push S).push A).push B).push D
  let φ : BinarySchema 5 := {
    code := closedₛ ask_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a C : φ.denote ρ a C ↔ Ask_d pairs w S A B D a C :=
    readₛ ask_sat_l pairs Z.1 ((ρ.push a).push C)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtainₛ X,px := ⟪𝒫(A)⟫
  obtain_dep ⟨F,law⟩ := reflect_three Z φ ρ _ rel w D X Q
  refine ⟨F,?_⟩
  intro χ I N hull wn fn z Y H hz dense hq zn yn hn
  obtain_dep ⟨a,code⟩ := tag Z z Y H
  obtain_dep ⟨U,sing⟩ := KP.exists_singleton kp H
  obtain_dep ⟨C,c⟩ := offers Z w S A B D Y U z
  obtain_dep ⟨K,kn,z',Y',H',V,e,one',r⟩ := law χ I N hull wn fn z Y H a hz
    ((px Y).mpr fun d h => (dense.1 d h).1) hq zn yn hn code ⟨C,z,Y,H,U,code,sing,c⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq code e
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have fv := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
    (a := H) (Y := V) (fun y => (one' y).trans ⟨Or.inr,fun h => h.resolve_left (empty y)⟩)
  exact ⟨K,V,kn,(req z K).mpr ⟨hz,Y,V,dense,fv,
    fun x hx => ((one' x).mp hx).symm ▸ hq,r⟩,(one' H).mpr rfl,r⟩

variable (M : Structure.{u}) in
set_predicate Find_d / find_m (A a d) in M :=
  ⟪∃ t q Y, tag_sat_l(a,t,q,Y) ∧ Laver.covers_sat_l(A,t,q,Y,d)⟫

theoremₛ cover_in (w S A : M.Domain) :
    OnHulls pairs w (fun N => ∀ t q Y, M.mem t S → M.mem q A → M.MemberSubset Y A →
      M.mem t N → M.mem q N → M.mem Y N →
      (∃ d, Laver.Covers_d M A t q Y d) → ∃ d, M.mem d N ∧ Laver.Covers_d M A t q Y d) := by
  let ρ := (Definable.nilEnv w).push A
  let φ : BinarySchema 1 := {
    code := closedₛ find_m (.bound 2) (.bound 1) .newest }
  have rel a d : φ.denote ρ a d ↔ Find_d M A a d :=
    readₛ find_sat_l M Z.1 ((ρ.push a).push d)
      (.bound 2) (.bound 1) .newest
  obtainₛ X,px := ⟪𝒫(A)⟫
  obtain_dep ⟨F,law⟩ := reflect_three Z φ ρ _ rel w S A X
  refine ⟨F,?_⟩
  rintro χ I N hull wn fn t q Y ts qa ya tn qn yn ⟨d,hit⟩
  obtain_dep ⟨a,c⟩ := tag Z t q Y
  obtain_dep ⟨e,en,u,p,X',tag',r⟩ := law χ I N hull wn fn t q Y a ts qa
    ((px Y).mpr ya) tn qn yn c ⟨d,t,q,Y,c,hit⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq c tag'
  exact ⟨e,en,r⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
