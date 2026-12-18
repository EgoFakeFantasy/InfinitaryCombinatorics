import MadGuides
import OldReals

/-! The checked tight family and the minimum MAD size at the end of the iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad
open RowQuotient Miller Values
variable {w κ A b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
variable (θ : UnarySchema 2)

open YesMetaZFC.SetTheory.Combinatorics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TightOne_d / tightOne_m () bound in M using I :=
  ⟪∃ w k A, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ tightMad_sat_l(w,A) ∧ madLeast_sat_l(w,k)⟫

noncomputable def tightOne : Sentence := ⟨tightOne_m,tightOne_m_freeClosed⟩

/-- Uncountability uses the unbounded family extracted from any proposed
smaller MAD. The upper bound needs only the size of the preserved family. -/
theoremₛ least_one (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (size : M.CardinalLessOrEqual pairs A κ) (fam : MadFamily_d pairs w A) :
    MadLeast_d pairs w κ := by
  refine ⟨one.isCardinal zf pairs,⟨A,size,fam⟩,?_⟩
  intro μ lt B small mad
  obtain_dep ⟨X,tiny,unb⟩ := unbounded_of_mad Z hw (one.1.mem lt) small mad
  obtain_dep ⟨h,fh,bound⟩ := countable_bounds Z hw one μ X lt tiny unb.1
  obtain_dep ⟨x,hx,no⟩ := unb.2 h fh
  exact no (Strict_d.le (bound x hx))

theoremₛ small_tight (proper : Definable.IsProper.{u} θ)
    (proof : Derives ZFC (keepsTight θ)) : Definable.Result.{u} θ tightOne true := by
  apply Definable.old_family θ proper (fun _ z => TightMad_d (pairing z))
    (fun _ z => TightMad_d (pairing z))
  · intro G z w a c P ch
    obtain ⟨hw,first,_,power,size⟩ := ch
    obtain_dep ⟨A,mad,hit⟩ := one_hit_of_ch z hw first power size
    have zz := ZFC.models_zf_l z
    have sub : G.MemberSubset A P := fun x hx => (power x).mpr (mad.2.1 x hx).1
    obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zz (pairing z) sub
    obtain_dep ⟨g,hg⟩ := size.2.symm zz (pairing z)
    exact ⟨A,ZF.exists_compositionInjection zz (pairing z) hf hg.1,
      mad,tight_of_one_hit z hw mad hit⟩
  · intro G z _ _ w X b δ F K i D V U hw fam it hd hv gen
    exact CheckedLaw.preserves_support z θ tightSchema true (fun _ C => TightMad_d (pairing C))
      (fun _ C η => tightMad_sat_l (pairing C) C.1 η (.bound 1) .newest)
      proof hw fam it hd hv gen
  intro N z w k X hw one size fam η
  exact (tightOne_sat_l (pairing z) z.1 η).mpr ⟨w,k,X,hw,one,size,fam,least_one z hw one size fam.1⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
