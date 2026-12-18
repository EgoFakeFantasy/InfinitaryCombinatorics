import RandomShift

/-! Acting on arbitrary new sequences in a lifted hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable (M : Structure.{u}) in
set_predicate Target_d / target_m (f F n v) in M :=
  ⟪∃ z y T t, entry_sat_l(n,z,F) ∧ entry_sat_l(z,y,f) ∧ RandomTree.tag_sat_l(y,v,T,t)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Reindex_d / reindex_m (w f F H) in M using I :=
  ⟪(∃ Y, Formula.satisfies_isFunctionFromTo_iff(H,w,Y)) ∧
    ∀ n v, entry_sat_l(n,v,H) → target_sat_l(f,F,n,v)⟫

set_predicate LiftMap_d / liftMap_m (w W f h) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(h) ∧
    ∀ F, Formula.satisfies_isFunctionFromTo_iff(F,w,W) →
      (∃ H, Reindex_d(w,f,F,H)) → ∃ H, entry_sat_l(F,H,h) ∧ Reindex_d(w,f,F,H)⟫

set_predicate LiftKey_d / liftKey_m (a G h) in M using I :=
  ⟪∃ w W f, triple_sat_l(a,w,W,f) ∧ LiftMap_d(w,W,f,h)⟫
end

theoremₛ reindex (total : ∀ n, M.mem n w → ∃ v, Target_d M f F n v) :
    ∃ H, Reindex_d pairs w f F H := by
  let ρ := ((Definable.nilEnv w).push f).push F
  let φ : BinarySchema 2 := {
    code := closedₛ target_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n v : φ.denote ρ n v ↔ Target_d M f F n v :=
    readₛ target_sat_l M Z.1 ((ρ.push n).push v)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y,cover⟩ := ZF.collection_exists_d zf φ ρ w (by
    intro n hn
    obtain_dep ⟨v,hv⟩ := total n hn
    exact ⟨v,(rel n v).mpr hv⟩)
  obtain_dep ⟨H,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Y) cover
  exact ⟨H,⟨Y,fn⟩,fun n v nv => (rel n v).mp (sel n v nv)⟩

theoremₛ lift_map (w W f : M.Domain) : ∃ h, LiftMap_d pairs w W f h := by
  obtainₛ A,space := ⟪w ⟶ W⟫ using pairs
  let ρ := ((Definable.nilEnv w).push w).push f
  let φ : BinarySchema 2 := {
    code := closedₛ reindex_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel F H : φ.denote ρ F H ↔ Reindex_d pairs w f F H :=
    readₛ reindex_sat_l pairs Z.1 ((ρ.push F).push H)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fn,pick⟩ := select_partial Z φ ρ _ rel A
  exact ⟨h,fn,fun F hf ready => pick F ((space F).mpr hf) ready⟩

noncomputable def postcompose : UnarySchema 2 :=
  { code := closedₛ liftKey_m (.bound 2) (.bound 1) .newest }

theoremₛ lift_key (key : Triple_d M a w W f) (G h : M.Domain) :
    postcompose.denote (((Definable.nilEnv G).push a).push G) h ↔ LiftMap_d pairs w W f h := by
  have law : postcompose.denote (((Definable.nilEnv G).push a).push G) h ↔
      LiftKey_d pairs a G h := by
    unfold postcompose
    exact readₛ liftKey_sat_l pairs Z.1 ((((Definable.nilEnv G).push a).push G).push h)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_,fun h => ⟨w,W,f,key,h⟩⟩
  rintro ⟨_,_,_,code,ok⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj_l M key code
  exact ok

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

/-- A new sequence in the lift need not come from an old sequence.
Reindex it directly in the lift by a preselected ground table. -/
theoremₛ hull_reindex (hull : Hsub_d pairs w χ I N) (closed : PairClosed M K)
    (sel : Chooser Z postcompose K b d) (dn : M.mem d N)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B Ω)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N w)
    (wn' : Inside M K N W) (fn : Inside M K N f)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M B R B Ω t (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z)
    {I' N' : (later).Domain}
    (inner : Hsub_d (pairing ez) (e w) (e χ) I' N')
    (ng : ∀ x, x ∈ N' ↔ Ng_mem_d M B R B Ω N x)
    {F : (later).Domain} (Fmem : Ng_mem_d M B R B Ω N F)
    (seq : (later).IsSetFunctionFromTo (pairing ez) F (e w) (e W))
    (total : ∀ n, n ∈ e w → ∃ v, Target_d (later) (e f) F n v) :
    ∃ H, Ng_mem_d M B R B Ω N H ∧ Reindex_d (pairing ez) (e w) (e f) F H := by
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) name.1
  have filter := gname_value_l zf row.order gen name vg e chk
  obtain_dep ⟨a,ha,key⟩ := inside_triple Z hull closed wn wn' fn
  obtain_dep ⟨h,hn,funcH,mapF⟩ := hull_witness Z hull closed sel dn row gen bn rn ha e chk filter _
    (lift_key ez (image_triple e full key) G) (lift_map ez (e w) (e W) (e f))
  obtain_dep ⟨H,fh,shift⟩ := mapF F seq (reindex ez total)
  exact ⟨H,(ng H).mp (hull_lookup ez inner funcH ((ng h).mpr hn) ((ng F).mpr Fmem) fh),shift⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
