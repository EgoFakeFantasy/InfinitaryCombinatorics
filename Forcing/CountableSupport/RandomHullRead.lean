import RandomLift
import HullDecode
import RandomReadback
import TraceExtension

/-! All new tests in a lifted hull are read from its ground trace. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReadKey_d / readKey_m (a G F) in M using I :=
  ⟪∃ w Q, kpair_sat_l(a,w,Q) ∧ RandomCode.readers_sat_l(w,Q,G,F)⟫

noncomputable def forReaders : UnarySchema 2 :=
  { code := closedₛ readKey_m (.bound 2) (.bound 1) .newest }

theoremₛ read_law (key : KPair_d M a w Q) (G F : M.Domain) :
    forReaders.denote (((Definable.nilEnv G).push a).push G) F ↔
      RandomCode.Readers_d pairs w Q G F := by
  have law : forReaders.denote (((Definable.nilEnv G).push a).push G) F ↔
      ReadKey_d pairs a G F := by
    unfold forReaders
    exact readₛ readKey_sat_l pairs Z.1 ((((Definable.nilEnv G).push a).push G).push F)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨w,Q,key,h⟩⟩
  rintro ⟨_,_,key',ok⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  exact ok

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

theoremₛ check_info (row : Row_stage_d M α B R b) (gen : Generic_d M B R B Ω)
    (gb : Ω b) (e : M.Domain → (later).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B Ω t (e a)) :
    (∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) ∧ Function.Injective e := by
  obtain_dep ⟨g,val,all,inj⟩ := check_map_l row.order zf gen gb
  have eq : g = e := by
    funext a
    obtain_dep ⟨t,c,_⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (val a t c) (chk a t c)
  exact eq ▸ And.intro all inj

/-- The hypothesis on a master only asks about the decision tables
of the old hull, for this row. -/
def Tests (w b B R N : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → ∀ Ω, Generic_d M B R B Ω → Ω m →
    ∀ E J x, Alphabet_d pairs w E → M.MemberSubset x w →
      (∀ H, M.mem H N → Decisions_d M w B R H → Misses pairs w E J x H Ω) →
        ∀ z, Lift Z w b B R N E J x Ω z

/-- Lift one uniform reading function before choosing the new test.
A check-name trace then brings its value back to the old hull. -/
theoremₛ tests (hull : Hsub_d pairs w χ I N) (closed : PairClosed M K)
    (sel : Chooser Z forReaders K b f) (fn : M.mem f N)
    (row : Row_stage_d M α B R b)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N w)
    (qn : Inside M K N Q) (bank : Stock_d M w B R Q)
    (sub : M.MemberSubset Q P) (trace : Traced M N b P)
    (lift : Hlift_d M w δ F T b χ I N u v)
    (ad : M.mem α δ) (an : M.mem α N) (hb : ent α B F) (hr : ent α R T) :
    Tests Z w b B R N := by
  intro m master U gen gm E J x alpha real good ez
  intro e chk Y ng
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain ⟨full,inj⟩ := check_info Z row gen gb e chk
  obtain_dep ⟨L',N',inner,ng'⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name vg e chk
  obtain_dep ⟨a,key⟩ := (pairs).total w Q
  have ha := Inside.pair Z hull closed wn qn key
  obtain_dep ⟨H,hH,W,space,h,read⟩ := hull_witness Z hull closed sel fn row gen bn rn ha e chk filter _
    (read_law ez (image_kpair_l e full key) G)
    (RandomCode.readers ez (fun _ hf => read_all Z hull.1 row.order bank gen gb ez e chk full inj filter hf))
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l row.order zf gen) hull.1
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))
  refine ⟨(subset_iff e inj full).mpr real,?_⟩
  intro g gn funcG
  obtain_dep ⟨L,lq,gl⟩ := h.2.2 g ((space g).mpr funcG)
  obtain ⟨A,hq,rfl⟩ := (full Q L).mp lq
  have ready := hull_lookup ez inner h.1 ((ng' H).mpr hH) ((ng' g).mpr ((ng g).mp gn)) gl
  have old := traced_mem Z hull row bn.2 rn.2 trace gen master gm e chk full inj
    (sub A hq) ((ng' _).mp ready)
  have dec := (bank A).mp hq
  exact (misses_of_reader Z ez e inj full hull.1 nat alpha dec gen gb filter funcG
    (read g _ gl)).mp (good A old dec)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
