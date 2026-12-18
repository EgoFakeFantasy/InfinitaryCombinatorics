import WeakSentence
import LocalizationSentence

/-! The small bounding number in finite support models over CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable {κ P : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

theoremₛ full_unbounded (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) :
    UnboundedFamily pairs w N := by
  obtain ⟨fn,upper⟩ := Bounding.full Z hw space
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  refine ⟨fn,fun f ff => ?_⟩
  obtain_dep ⟨g,hg,lt⟩ := upper f ff
  exact ⟨g,hg,Strict_d.not_ge Z hw ff (fn g hg) ⟨o,ho,fun i _ _ => lt i⟩⟩

theoremₛ same_first {v l} (hw : M.IsOmega w) (hk : M.IsHartogsNumber pairs κ w)
    (hv : M.IsOmega v) (hl : M.IsHartogsNumber pairs l v) : w = v ∧ κ = l := by
  have eq := Structure.IsOmega.eq_l Z.1 hw hv
  subst v
  refine ⟨rfl,Z.1.eq_of_same_members κ l (fun x => ⟨fun hx => ?_,fun hx => ?_⟩)⟩
  · exact (hl.2 x (hk.1.mem hx)).mpr ((hk.2 x (hk.1.mem hx)).mp hx)
  exact (hk.2 x (hl.1.mem hx)).mpr ((hl.2 x (hl.1.mem hx)).mp hx)

theoremₛ least (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (size : M.CardinalLessOrEqual pairs X κ) (ub : UnboundedFamily pairs w X) :
    Values.UnbLeast_d pairs w κ := by
  refine ⟨one.isCardinal zf pairs,⟨X,size,ub⟩,?_⟩
  intro μ lt Y small unbounded
  obtain_dep ⟨h,fh,bound⟩ := countable_bounds Z hw one μ Y lt small unbounded.1
  obtain_dep ⟨x,hx,no⟩ := unbounded.2 h fh
  exact no (Strict_d.le (bound x hx))

/-- Use the ground function space of size at most ℵ₁ for the upper
bound. The lower bound runs over every countable family of the extension. -/
theoremₛ one {θ : UnarySchema 2} (spec : Definable.IsCCC.{u} θ)
    (keep : Derives ZFC (forced θ)) (ground : GroundCH_d pairs w κ γ P)
    (it : Row_iteration_d pairs false w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {v l} (nat : (later).IsOmega v)
    (first : (later).IsHartogsNumber (pairing ez) l v) :
    Values.UnbLeast_d (pairing ez) v l := by
  obtain ⟨hw,hk,hc,power,ch⟩ := ground
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
  have wn := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have real := (Values.checked_successors Z spec hw hk hc it hd hv gen ez e chk all inj wn).1
  have eq := same_first ez wn real nat first
  rw [← eq.1,← eq.2]
  obtain_dep ⟨W,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨f,hf⟩ := function_space_bound Z hw power space
  obtain_dep ⟨g,hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  have old := preserves Z θ keep hw (full_unbounded Z hw space)
    (space_directed Z hw space) it hd hv gen
  exact least ez wn real ⟨e j,image_injection_l e inj all hj⟩
    ((unbounded_at_iff Z row.base ez e chk).mp old)

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
