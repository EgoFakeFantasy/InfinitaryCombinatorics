import CategoryProjection

/-! Cohen reals in any outer model containing the indicated factor generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open Stem Localization
variable {C₁ R₁ : BinarySchema 1}

/-- The image of a single generic real meets every old coded sequence
of dense open sets, including codes with nonstandard rows. -/
theoremₛ adds_cohen {N : Structure.{u}} (nz : N.Models ZFC) (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w w S)
    (pos : Order_d C₁ R₁ pairs w A T b) (side : HighSide pairs C₁ R₁ w)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    ∃ g, N.IsSetFunctionFromTo (pairing nz) g (j w) (j w) ∧
      ∀ D, DenseRows_d M w S D → Meets_d N (j w) (j S) (j D) g := by
  obtain_dep ⟨d,fn,read⟩ := slot_graph Z nz pos j inj full sub gen
    (fun _ _ _ hp ps => sequence_in Z pos side gen hp ps) (fun _ => high_total Z hw pos side gen)
  obtain_dep ⟨h,col⟩ := colors Z hw
  obtain_dep ⟨g,fg,comp⟩ := ZF.exists_compositionFunction (ZFC.models_zf_l nz) (pairing nz) fn
    (image_function_l j inj full col.1)
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  refine ⟨g,fg,fun D dense z hz => ?_⟩
  obtain ⟨k,hk,rfl⟩ := (full w z).mp hz
  let ρ := ((((Definable.nilEnv w).push S).push D).push h).push k
  let φ : UnarySchema 4 := {
    code := closedₛ projects_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Projects_d M S D h k q :=
    readₛ projects_sat_l M Z.1 (ρ.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,hq,hits⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,le,hits⟩ := lift_row Z hw space pos side col dense hk hp
    exact ⟨q,hq,le,(rel q).mpr hits⟩)
  obtain_dep ⟨r,F,qr,t,ht,kt,proj⟩ := (rel q).mp hits
  have push {i x f} := (image_entry_iff_l j inj full (KP.exists_pair kp) nz.1 i x f).mp
  refine ⟨j t,mem.mpr ht,push kt,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := (full t v).mp hv
  obtain_dep ⟨n,hn,ft⟩ := (space t).mp ht
  obtain_dep ⟨i,x,ux⟩ := ft.1.1 u hu
  have ix : Entry_d M i x t := ⟨u,ux,hu⟩
  have hi := (hw.isOrdinal kp).transitive n hn i (ft.input_mem_of_pairMember ix)
  obtain_dep ⟨a,ia,ax⟩ := proj i x ix
  have cell : Cell M (fun p => N.mem (j p) H) i a := ⟨q,r,F,hq,qr,ia⟩
  have edge := (read (j i) (j a)).mpr ⟨mem.mpr hi,slot_image Z nz j inj full cell⟩
  obtain_dep ⟨v,vi,hv⟩ := (comp _ _).mpr ⟨mem.mpr hi,j a,edge,push ax⟩
  exact kpair_unique_l N nz.1 vi (image_kpair_l j full ux) ▸ hv

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
