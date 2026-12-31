import RandomHullRead
import RandomChoice

/-! Simultaneous preparation of decision tables at every member prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

variable (M : Structure.{u}) in
set_predicate Bank_d / bank_m (w y Q) in M :=
  ⟪∀ D V, kpair_sat_l(y,D,V) → RandomCode.stock_sat_l(w,D,V,Q)⟫

theoremₛ banks (w K : M.Domain) :
    ∃ g, Selects pairs K g (Bank_d M w) := by
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {
    code := closedₛ bank_m (.bound 2) (.bound 1) .newest }
  have rel y Q : φ.denote ρ y Q ↔ Bank_d M w y Q :=
    readₛ bank_sat_l M Z.1 ((ρ.push y).push Q)
      (.bound 2) (.bound 1) .newest
  apply select_class Z φ ρ _ rel
  intro y _
  by_cases some : ∃ D V, KPair_d M y D V
  · obtain_dep ⟨D,V,pair⟩ := some
    obtain_dep ⟨Q,law⟩ := stock Z w D V
    refine ⟨Q,?_⟩
    intro A T key
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
    exact law
  exact ⟨w,fun D V key => (some ⟨D,V,key⟩).elim⟩

/-- A common set bounding the codes on all suborders of A. -/
def Room (M : Structure.{u}) (w A P : M.Domain) : Prop :=
  ∀ B R Q, M.MemberSubset B A → Stock_d M w B R Q → M.MemberSubset Q P

include Z in
theoremₛ room (w A : M.Domain) : ∃ P, Room M w A P := by
  obtainₛ W,pr := ⟪w × w⟫ using pairs
  obtainₛ L,rect := ⟪W × A⟫ using pairs
  obtainₛ P,powL := ⟪𝒫(L)⟫
  exact ⟨P,fun _ _ _ sub bank H h =>
    (powL H).mpr (packed_sub Z pr rect sub ((bank H).mp h).1)⟩

def Readable (w b F T A N : M.Domain) : Prop :=
  ∀ α B R, M.mem α N → ent α B F → ent α R T → M.MemberSubset B A →
    Tests Z w b B R N ∧ ∃ Q, M.mem Q N ∧ Stock_d M w B R Q

/-- Two selectors work simultaneously on every row in the hull.
No list of all those rows in the smaller model is assumed. -/
theoremₛ read_seed (hw : M.IsOmega w) (sys : Row_system_d pairs δ F T b) (A : M.Domain) :
    ∃ C, ∀ χ I N, Hsub_d pairs w χ I N → M.mem w N → M.mem F N → M.mem T N → M.mem C N →
      ∀ u v, Hlift_d M w δ F T b χ I N u v → Readable Z w b F T A N := by
  obtain_dep ⟨P,sup⟩ := room Z w A
  obtain_dep ⟨t,G,graph,pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b P
  obtainₛ Y,pw := ⟪𝒫(P)⟫
  obtain_dep ⟨a,ag⟩ := (pairs).total P G
  obtain_dep ⟨U,seed⟩ := RandomTree.tag Z F T Y
  obtain_dep ⟨U',uw⟩ := (pairs).total U w
  obtain_dep ⟨κ,K,reg,lt,layer,cover⟩ := ZFC.h_cover_l pairs Z hw U'
  have tr := ZF.h_transitive_l pairs zf layer
  have closed : PairClosed M K := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain ⟨uk,wk⟩ := trans_kpair_l tr cover uw
  obtain_dep ⟨l,kl,ft⟩ := seed
  obtain ⟨lk,yk⟩ := trans_kpair_l tr uk kl
  obtain ⟨fk,tk⟩ := trans_kpair_l tr lk ft
  obtain_dep ⟨f,sel⟩ := name_selector Z forReaders b K
  obtain_dep ⟨g,index⟩ := banks Z w K
  obtain_dep ⟨C,key⟩ := RandomTree.tag Z f g a
  refine ⟨C,?_⟩
  intro χ I N hull wn fn tn cn u v lift α B R an hb hr sub
  obtain ⟨nf,ng,na⟩ := tag_from Z hull cn key
  obtain ⟨pn,gn⟩ := hull_coords Z hull na ag
  have bn : Inside M K N B := ⟨(trans_entry_l tr fk hb).2,hull_lookup Z hull sys.conditions.2.1 fn an hb⟩
  have rn : Inside M K N R := ⟨(trans_entry_l tr tk hr).2,hull_lookup Z hull sys.relations.2.1 tn an hr⟩
  obtain_dep ⟨y,pair⟩ := (pairs).total B R
  have iy := Inside.pair Z hull closed bn rn pair
  obtain_dep ⟨Q,qn,law⟩ := Selects.lookup Z index hull ng iy.2 iy.1
  have bank := law B R pair
  have qp := sup B R Q sub bank
  refine ⟨?_,Q,qn,bank⟩
  exact tests Z hull closed sel nf (sys.stages α B R hb hr) bn rn ⟨wk,wn⟩
    ⟨tr Y yk Q ((pw Q).mpr qp),qn⟩ bank qp ⟨pn,G,t,gn,graph,pt⟩
    lift ((sys.conditions.2.2 α).mpr ⟨B,hb⟩) an hb hr

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
