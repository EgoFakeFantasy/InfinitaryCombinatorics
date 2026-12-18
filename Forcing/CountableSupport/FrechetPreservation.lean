import FrechetGood
import WeakSentence

/-! Preservation for arbitrary names and unbounded families over a σ-Fréchet-linked forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Frechet
open Bounding
variable {w X N b B R D V F K H G L p f g k n i Y S q A : M.Domain}

/-- The ground test is chosen before the generic. No totality of the
name is required away from the generics where it names a function. -/
theoremₛ name_good (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (cover : Sigma_d pairs w D V) (b t : M.Domain) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧
      ∀ g, M.IsSetFunctionFromTo pairs g w w → ¬ LeStar M w g h →
      ∀ U, Generic_d M D V D U → U b →
      let E := extension_l M zf D V D U
      ∀ (ez : E.Models ZFC) (e : M.Domain → E.Domain),
        (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ f, Qval_d M D V D U t f → E.IsSetFunctionFromTo (pairing ez) f (e w) (e w) →
          ¬ LeStar E (e w) (e g) f := by
  obtain_dep ⟨H,T,meaning⟩ := Bounding.name_table Z O w b t
  obtain_dep ⟨h,fh,win⟩ := good Z hw T cover
  refine ⟨h,fh,?_⟩
  rintro g fg no U gen gb E ez e chk all inj f val ff ⟨j,hj,bound⟩
  obtain ⟨k,hk,rfl⟩ := (all w j).mp hj
  let η := ((((Definable.nilEnv H).push w).push H).push g).push k
  let φ : UnarySchema 4 := {
    code := closedₛ beats_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote η q ↔ Beats_d M w H g k q :=
    readₛ beats_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,test⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q,hq,qp,hit⟩ := win g fg no k hk p hp
    exact ⟨q,hq,qp,(rel q).mpr hit⟩)
  obtain_dep ⟨i,hi,ki,u,iu,x,xu,mark⟩ := (rel q).mp test
  have ix := meaning U gen gb ez e chk all inj f val ff q gq i x mark
  have mem {a c} : E.mem (e a) (e c) ↔ M.mem a c := image_member_l e inj all
  rcases bound _ (mem.mpr hi) (mem.mpr ki) _ _
      ((image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mp iu) ix with eq | ux
  · exact KP.mem_irrefl_d kp x (inj eq ▸ xu)
  exact KP.mem_irrefl_d kp u (((hw.isOrdinal kp).mem (fg.output_mem_of_pairMember iu)).transitive
    x xu u (mem.mp ux))

/-- Every unbounded ground family is preserved by one such forcing. -/
theoremₛ preserve {U : M.Domain → Prop} (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (cover : Sigma_d pairs w D V) (gen : Generic_d M D V D U) (gb : U b)
    (ub : UnboundedFamily pairs w X) : UnboundedAt Z w X b D V U := by
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O zf gen gb
  refine ⟨ez,e,chk,?_,fun f ff => ?_⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := (all X y).mp hy
    exact image_function_l e inj all (ub.1 g hg)
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) f
  obtain_dep ⟨h,fh,test⟩ := name_good Z hw O cover b t
  obtain_dep ⟨g,hg,no⟩ := ub.2 h fh
  exact ⟨e g,(image_member_l e inj all).mpr hg,
    test g (ub.1 g hg) no U gen gb ez e chk all inj f val ff⟩

/-- Feed the one-step theorem directly to the finite support theorem. -/
theoremₛ step (θ : UnarySchema 2) (spec : Definable.Ordered.{u} θ)
    (sigma : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ w, N.IsOmega w →
        Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
        Sigma_d (pairing C) w (η.bound 1) (η.bound 2)) : WeakBounding.Step.{u} θ := by
  intro N C η sat w X U hw gen ub
  have top := (spec.valid N C η sat).2
  obtain ⟨O,cover⟩ := sigma N C η sat w hw
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p _ hp top.1 (top.2 p (gen.proper p hp).1)
  exact ⟨O,preserve C hw O cover gen gb ub⟩

end Frechet


end InfinitaryCombinatorics.CountableSupport
