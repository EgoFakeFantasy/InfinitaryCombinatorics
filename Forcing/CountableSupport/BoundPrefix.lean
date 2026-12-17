import BoundFactor
import UnboundedLimit
import AllGenerics

/-! Preservation of a fixed pointwise cofinal family across successor rows and limits of uncountable cofinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

variable {α β B R δ F K : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

theoremₛ checked_iff (base : M.mem b D) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    atRow D V U ↔ Cofinal_d (pairing ez) (e ω) (e W) := by
  refine ⟨?_,fun h => ⟨ez,e,chk,h⟩⟩
  rintro ⟨_,i,ci,cof⟩
  have eq : i = e := by
    funext a
    obtain_dep ⟨s,hs,_⟩ := zf_check_l M zf base a
    exact qval_unique_l (ci a s hs) (chk a s hs)
  subst i
  exact cof

theoremₛ successor_row {θ : UnarySchema 2} {ρ : Env M 0}
    (spec : Definable.Ordered.{u} θ) (step : Step.{u} θ) (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : atRow B R cut) : atRow D V U := by
  refine Miller.checked_factor Z spec Property cofinalFormula read ?_ hw it succ hb hr hd hv gen before
  intro N C η sat w X G nat g old
  obtain ⟨O,bounds⟩ := step N C η sat
  have top := (spec.valid N C η sat).2
  obtain_dep ⟨p,gp⟩ := g.inhabited
  have gb := g.upward p _ gp top.1 (top.2 p (g.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O (ZFC.models_zf_l C) g gb
  have ez := preserves_zfc_l O C g
  exact ⟨O,ez,e,chk,preserve C nat O g gb ez e chk all inj old (fun Y => bounds w Y nat)⟩

/-- At a limit where countable supports are bounded, read the whole
graph on ω × ω at one prefix, then transport its strict witness. -/
theoremₛ bounded_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K) (lim : BoundedLimit Z ω β)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (family : ∀ g, M.mem g W → M.IsSetFunctionFromTo pairs g ω ω)
    (before : Miller.Before Z Property ω W b F K U β) : atRow D V U := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  have small : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain_dep ⟨ez,e,chk,all,inj,_,source⟩ := read_subsets_bounded Z hw count rule pr it lim hd hv gen
  refine ⟨ez,e,chk,?_,fun f hf => ?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := (all W g).mp hg
    exact image_function_l e inj all (family x hx)
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj all prod
  obtain_dep ⟨a,B,R,r,ha,hb,hr,_,nr,val⟩ := source f (graph_sub ez square hf)
  have st := it.1.stages a B R hb hr
  have link := it.1.links a β B R D V hb hr hd hv (lim.1.1.transitive.memberSubset ha)
  obtain_dep ⟨j,h⟩ := prefix_model Z st.order (it.1.stages β D V hd hv).order link gen
  obtain_dep ⟨i,ci,comm⟩ := prefix_checks Z h it.1 hb hr e chk
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := fun p => M.mem p B ∧ U p) nr
  have same := qval_unique_l (h.names y r vy) val
  rw [← same,← comm ω] at hf
  have fn := reflect_graph h.zfc ez j h.injective h.full hf
  have cof := (checked_iff Z st.base h.zfc i ci).mp (before a ha B R hb hr)
  obtain_dep ⟨g,hg,lt⟩ := cof.2 y fn
  rw [← same,← comm W]
  exact ⟨j g,(image_member_l j h.injective h.full).mpr hg,
    (lt_image h.zfc ez j h.injective h.full fn (cof.1 g hg)).mpr lt⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
