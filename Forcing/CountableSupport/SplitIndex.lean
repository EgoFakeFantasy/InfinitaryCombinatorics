import SplitReading
import HullDecode

/-! Simultaneous readings for arbitrary infinite reals of a lifted hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Readers_d / readers_m (ω j Q G F) in M using I :=
  ⟪∃ D, Formula.satisfies_isFunctionFromTo_iff(F,D,Q) ∧
    ∀ Y, infiniteReal_sat_l(ω,Y) → ∃ H ∈ Q, entry_sat_l(Y,H,F) ∧ decodes_sat_l(ω,j,G,Y,H)⟫

set_predicate ReaderKey_d / readerKey_m (a G F) in M using I :=
  ⟪∃ ω j Q, triple_sat_l(a,ω,j,Q) ∧ readers_sat_l(ω,j,Q,G,F)⟫
end

noncomputable def readerSchema : UnarySchema 2 :=
  { code := closedₛ readerKey_m (.bound 2) (.bound 1) .newest }

theoremₛ reader_law (key : Triple_d M a ω j Q) (G F : M.Domain) :
    readerSchema.denote (((Definable.nilEnv G).push a).push G) F ↔ Readers_d pairs ω j Q G F := by
  have law : readerSchema.denote (((Definable.nilEnv G).push a).push G) F ↔
      ReaderKey_d pairs a G F := by
    unfold readerSchema
    exact readₛ readerKey_sat_l pairs Z.1 ((((Definable.nilEnv G).push a).push G).push F)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨ω,j,Q,key,h⟩⟩
  rintro ⟨_,_,_,key',ok⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj_l M key key'
  exact ok

theoremₛ readers {G} (all : ∀ Y, InfiniteReal_d M ω Y →
    ∃ H, M.mem H Q ∧ Decodes_d M ω j G Y H) :
    ∃ F, Readers_d pairs ω j Q G F := by
  obtainₛ D,cut := ⟪Y ∈ 𝒫(ω) | infiniteReal_sat_l(ω,Y)⟫
  let ρ := (((Definable.nilEnv ω).push ω).push j).push G
  let φ : BinarySchema 3 := {
    code := closedₛ decodes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel Y H : φ.denote ρ Y H ↔ Decodes_d M ω j G Y H :=
    readₛ decodes_sat_l M Z.1 ((ρ.push Y).push H)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := Q) (by
    intro Y hy
    obtain_dep ⟨H,hq,law⟩ := all Y ((cut Y).mp hy).2
    exact ⟨H,hq,(rel Y H).mpr law⟩)
  refine ⟨F,D,fn,?_⟩
  intro Y big
  obtain_dep ⟨H,hq,e⟩ := fn.2.2 Y ((cut Y).mpr ⟨big.1,big⟩)
  exact ⟨H,hq,e,(rel Y H).mp (pick Y H e)⟩

/-- The choice function is picked once in the lifted hull, before
looking at Y. Its output lies in the check image of the old set of
tables, so the ground trace theorem brings the table back to N. -/
theoremₛ hull_table (hull : Hsub_d pairs ω χ I N)
    (closed : PairClosed M K) (sel : Chooser Z readerSchema K b f) (fn : M.mem f N)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (master : Mstr_d M B R B N m) (gm : U m)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N ω)
    (jn : Inside M K N j) (hj : M.mem j ω) (qn : Inside M K N Q)
    (prod : M.IsCartesianProduct pairs W ω ω) (prod' : M.IsCartesianProduct pairs L W A)
    (sub : M.MemberSubset B A) (power : M.IsPowerSetOf P L) (trace : Traced M N b P)
    (set : TableSet_d M ω B R P Q)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B U c (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {I' N' : (later).Domain}
    (inner : Hsub_d (pairing (preserves_zfc_l row.order Z gen)) (e ω) (e χ) I' N')
    (ng : ∀ x, x ∈ N' ↔ Ng_mem_d M B R B U N x)
    {Y : (later).Domain} (yn : Ng_mem_d M B R B U N Y)
    (big : InfiniteReal_d (later) (e ω) Y) :
    ∃ H, M.mem H P ∧ M.mem H N ∧ OpenRows_d M ω B R H ∧
      ∀ n, M.mem n ω → (e n ∈ Y ↔ ∃ r, U r ∧ RowHit_d M H j n r) := by
  have ez := preserves_zfc_l row.order Z gen
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name vg e chk
  obtain_dep ⟨a,ha,key⟩ := inside_triple Z hull closed wn jn qn
  obtain_dep ⟨F,hf,D,func,read⟩ := hull_witness Z hull closed sel fn row gen bn rn ha e chk filter _
    (reader_law ez (image_triple e full key) G) (readers ez (by
      intro T inf
      obtain_dep ⟨H,hq,val⟩ := table_read Z hull.1 row gen e chk full inj prod prod' sub power set hj inf
      exact ⟨e H,(image_member_l e inj full).mpr hq,(decode_iff Z ez.1 e full inj filter).mpr val⟩))
  obtain_dep ⟨h,hq,yh,val⟩ := read Y big
  have ready := hull_lookup ez inner func.1 ((ng F).mpr hf) ((ng Y).mpr yn) yh
  obtain ⟨H,hH,rfl⟩ := (full Q h).mp hq
  obtain ⟨hp,rich⟩ := (set H).mp hH
  exact ⟨H,hp,traced_mem Z hull row bn.2 rn.2 trace gen master gm e chk full inj hp
    ((ng _).mp ready),rich,(decode_iff Z ez.1 e full inj filter).mp val⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
