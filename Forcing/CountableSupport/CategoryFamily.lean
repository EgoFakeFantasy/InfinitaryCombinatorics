import CategoryWords
import SplitTransport

/-! Coding entire families of meager sets and reflecting their dense open requirements. -/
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

/-- Pick actual codes for a small family of meager sets. A choice of
outer codes in an external list would not suffice for prefix reading. -/
theoremₛ code_family (prod : M.IsCartesianProduct pairs W w S)
    (ord : M.IsOrdinal k) (size : M.CardinalLessOrEqual pairs A k)
    (all : ∀ X, M.mem X A → Meager_d M w S X) :
    ∃ H, M.CardinalLessOrEqual pairs H k ∧
      (∀ R, M.mem R H → M.MemberSubset R W ∧ DenseRows_d M w S R) ∧
      ∀ X, M.mem X A → ∃ R, M.mem R H ∧ Covers_d M w S X R := by
  obtainₛ P,power := ⟪𝒫(W)⟫
  let ρ := ((Definable.nilEnv w).push w).push S
  let φ : BinarySchema 2 := {
    code := closedₛ covers_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X R : φ.denote ρ X R ↔ Covers_d M w S X R :=
    readₛ covers_sat_l M Z.1 ((ρ.push X).push R)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := P) (by
    intro X hx
    obtain_dep ⟨R,sub,cover⟩ := restrict_code Z prod (all X hx)
    exact ⟨R,(power R).mpr sub,(rel X R).mpr cover⟩)
  obtainₛ H,ran := ⟪ranₛ(F)⟫
  refine ⟨H,small_range Z ord size fn.1 fn.2.1 ran,?_,?_⟩
  · intro R hr
    obtain_dep ⟨X,xr⟩ := (ran R).mp hr
    exact ⟨(power R).mp (fn.output_mem_of_pairMember xr),((rel X R).mp (law X R xr)).1⟩
  intro X hx
  obtain_dep ⟨R,xr⟩ := (fn.2.1 X).mp hx
  exact ⟨R,(ran R).mpr ⟨X,xr⟩,(rel X R).mp (law X R xr)⟩

include Z in
theoremₛ reflect_dense {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (dense : DenseRows_d N (e w) (e S) (e R)) : DenseRows_d M w S R := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  intro i hi s hs
  obtain_dep ⟨v,hv,sub,iv⟩ := dense _ (mem.mpr hi) _ (mem.mpr hs)
  obtain ⟨t,ht,rfl⟩ := (all S v).mp hv
  exact ⟨t,ht,(subset_iff e inj all).mp sub,
    (image_entry_iff_l e inj all (KP.exists_pair kp) nz.1 i t R).mpr iv⟩

theoremₛ unique_space (s : Fseq_space_d pairs w w S) (t : Fseq_space_d pairs w w T) : S = T :=
  Z.1.eq_of_same_members S T fun x => (s x).trans (t x).symm

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
