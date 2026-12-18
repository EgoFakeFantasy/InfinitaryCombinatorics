import MadBlockFamilies
import WeakValue

/-! The preservation statement in the sentence calculus and the two bounds on 𝔞. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (θ : UnarySchema 2)

/-- The object formula explicitly includes the full MAD and tightness
clauses, as well as the simultaneous one-member property. -/
noncomputable def forced : Sentence := CheckedLaw.forced θ familySchema

theoremₛ derives (spec : Definable.IsCCC.{0} θ) (keep : CheckedLaw.Step.{0} θ Property) :
    Derives ZFC (forced θ) :=
  CheckedLaw.derives θ familySchema Family reads (all_rows θ spec keep)

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Choose the family using the ground theorem, then apply the
preservation sentence in the actual iteration. -/
theoremₛ small (spec : Definable.IsCCC.{u} θ) (keep : Derives ZFC (forced θ))
    (ch : GroundCH_d pairs w κ γ P)
    (it : Row_iteration_d pairs false w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {v l} (nat : (later).IsOmega v)
    (first : (later).IsHartogsNumber (pairing ez) l v) :
    ∃ A, (later).CardinalLessOrEqual (pairing ez) A l ∧ Family_d (pairing ez) v A := by
  obtain ⟨hw,hk,hc,power,card⟩ := ch
  obtain_dep ⟨A,⟨f,hf⟩,fam⟩ := from_ch Z hw hk power card
  obtain_dep ⟨_,e,chk,old⟩ :=
    CheckedLaw.preserves Z θ familySchema Family reads keep hw fam it hd hv gen
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨j,cj,all,inj⟩ := check_map_l st.order zf gen gb
  have eq : e = j := by
    funext a
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (chk a s cs) (cj a s cs)
  subst e
  have wn := image_omega_kp_l j inj all zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have real := (Values.checked_successors Z spec hw hk hc it hd hv gen ez j cj all inj wn).1
  have same := WeakBounding.same_first ez wn real nat first
  rw [← same.1,← same.2]
  exact ⟨j A,⟨j f,image_injection_l j inj all hf⟩,old⟩

/-- The converse bound uses every competing MAD family of the
extension via the established inequality 𝔟 ≤ 𝔞. -/
theoremₛ least (hw : M.IsOmega w) (ub : Values.UnbLeast_d pairs w κ)
    (cap : M.CardinalLessOrEqual pairs A κ) (family : Family_d pairs w A) :
    Values.MadLeast_d pairs w κ := by
  refine ⟨ub.1,⟨A,cap,family.2.2.2.1⟩,?_⟩
  intro μ lt B size mad
  obtain_dep ⟨X,tiny,unb⟩ := unbounded_of_mad Z hw (ub.1.1.mem lt) size mad
  exact ub.2.2 μ lt X tiny unb

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
