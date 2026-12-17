import CategoryIdentities
import CategoryModels

/-! All four category characteristics equal the continuum in the Hechler extension. -/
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

open Stem Definable

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllLarge_d / allLarge_m () bound in M using I :=
  ⟪∃ w k c P S N, Values.baseValues_sat_l(w,k,c,P) ∧
    spectrum_sat_l(w,S,N,c,c,c,c)⟫

noncomputable def allLarge : Sentence := ⟨allLarge_m,allLarge_m_freeClosed⟩

theoremₛ high_hechler : HighFactor.{u} natStemTest domTest :=
  fun _ z {_} hw => natural_side z hw (dom_high z hw)

/-- The Hechler real supplies the high-tail projection. Reuse the
original 𝔟 and continuum calculation at the checked ordinals. -/
theoremₛ hechler_category : Result.{u} Hechler.formula allLarge false := by
  intro G z enum onto w k c P δ b F K D V ch it hd hv U gen η
  obtain ⟨wk,kc,_,_,reg⟩ := successor_facts z ch.1 ch.2.1 ch.2.2.1
  have wc := ch.2.2.1.1.transitive k kc w wk
  obtain_dep ⟨ez,e,Q,chk,full,inj,regular,prev,_⟩ :=
    final_values z Hechler.chain high_hechler Hechler.realSized enum onto ch it hd hv gen
  obtain_dep ⟨v,j,d,Y,base,bn,_⟩ := (Hechler.terminal_sat_l (pairing ez) ez.1 η).mp
    (Hechler.terminal_generic z enum onto ch it hd hv gen η)
  obtain ⟨rfl,_,rfl,_⟩ := align_base ez prev base
  have nat := prev.1
  obtain_dep ⟨S,N,space⟩ := universe_exists ez nat
  have size := size_bound ez nat prev.2.2.2.1 prev.2.2.2.2 space
  have cv : Cov_d (pairing ez) (e w) S N (e c) := by
    refine ⟨regular.1,singletons ez nat space regular.1.1 size,?_⟩
    intro i hi A small cover
    obtain_dep ⟨g,fg,miss⟩ := no_cover z Hechler.chain high_hechler ch.1 it reg wc hd hv gen
      ez e chk full inj nat regular S space.1 i A hi small (fun X hx => (cover.1 X hx).2)
    obtain_dep ⟨X,hx,gx⟩ := cover.2 g ((space.2 g).mpr fg)
    exact miss X hx gx
  exact (allLarge_sat_l (pairing ez) ez.1 η).mpr ⟨e w,e k,e c,Q,S,N,prev,
    at_high_b ez nat space prev.2.2.2.1 prev.2.2.2.2 bn cv⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
