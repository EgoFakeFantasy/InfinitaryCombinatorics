import CategoryMiller
import CategoryMembership
import WeakValue
import OldReals
import StemDifference

/-! Uniformity of the meager ideal from an old positive set. -/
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

theoremₛ non_one (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (space : Space_d pairs w S N) (size : M.CardinalLessOrEqual pairs X k)
    (pos : Positive_d M w S N X) : Non_d pairs w S N k := by
  refine ⟨one.isCardinal zf pairs,⟨X,size,pos⟩,?_⟩
  intro i hi A cap good
  obtain_dep ⟨g,fg,bd⟩ := countable_bounds Z hw one i A hi cap
    (fun x hx => (space.2 x).mp (good.1 x hx))
  exact good.2 (bounded_meager Z hw space.1 fg (fun x hx => (bd x hx).le))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NonOne_d / nonOne_m () bound in M using I :=
  ⟪∃ w k S N, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    space_sat_l(w,S,N) ∧ non_sat_l(w,S,N,k)⟫

noncomputable def nonOne : Sentence := ⟨nonOne_m,nonOne_m_freeClosed⟩

/-- In a CH ground the old Baire space has size ℵ₁. Properness
keeps this first Hartogs number. Nonmeagerness supplies its witness. -/
theoremₛ old_space (θ₀ : UnarySchema 2) (spec : Definable.IsProper.{u} θ₀)
    (keep : Derives ZFC (keepsNonmeager θ₀)) :
    Definable.Result.{u} θ₀ nonOne true := by
  apply old_reals θ₀ spec Property
  · intro G z _ _ ω N b δ F K i D V U hw old it hd hv gen
    obtain_dep ⟨S,words⟩ := ZF.fseq_space_exists_l (pairing z) (ZFC.models_zf_l z) hw ω
    have pos : Nonmeager_d (pairing z) ω N :=
      ⟨S,N,⟨words,old⟩,fun _ h => h,proper z hw words old⟩
    exact preserves z θ₀ keep hw pos it hd hv gen
  rintro G z w k Y hw one cap ⟨A,B,test,good⟩ η
  exact (nonOne_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,A,B,hw,one,test,non_one z hw one test cap good⟩

theoremₛ miller_uniformity : Definable.Result.{u} Miller.formula nonOne true :=
  old_space _ Miller.presentation.projections derives_millerNonmeager

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
