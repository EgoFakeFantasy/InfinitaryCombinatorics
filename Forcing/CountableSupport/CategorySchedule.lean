import CategoryReady
import StemAgreement

/-! A common schedule of internal finite words, independent of every meager set. -/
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

/-- A schedule on which each word appears arbitrarily late. -/
def Schedule (I : kpair_convention_l.Interpretation M) (w S J : M.Domain) : Prop :=
  M.IsSetFunctionFromTo I J w S ∧
    ∀ s, M.mem s S → ∀ k, M.mem k w → ∃ n, M.mem n w ∧ M.mem k n ∧ Entry_d M n s J

variable (M : Structure.{u}) in
private set_predicate Decode_d / decode_m (E h n t) in M :=
  ⟪∀ s a, entry_sat_l(s,a,E) → entry_sat_l(n,a,h) → Formula.satisfies_extensionalEq_iff_eq(s,t)⟫

theoremₛ schedule (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S) :
    ∃ J, Schedule pairs w S J := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨L,words,E,inj⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  have eq := unique_space Z space words
  subst L
  obtain_dep ⟨h,colors⟩ := Stem.colors Z hw
  let ρ := ((Definable.nilEnv w).push E).push h
  let φ : BinarySchema 2 := {
    code := closedₛ decode_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n t : φ.denote ρ n t ↔ Decode_d M E h n t :=
    readₛ decode_sat_l M Z.1 ((ρ.push n).push t)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := S) (by
    intro n hn
    obtain_dep ⟨a,_,na⟩ := colors.1.2.2 n hn
    by_cases used : ∃ t, Entry_d M t a E
    · obtain_dep ⟨t,ta⟩ := used
      refine ⟨t,inj.1.input_mem_of_pairMember ta,(rel n t).mpr ?_⟩
      intro s y sy ny
      have hy := colors.1.1.2 n y a ny na
      subst y
      exact inj.2 s t a sy ta
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    obtain_dep ⟨t,ft⟩ := ZF.exists_inclusionInjection zf pairs
      (show M.MemberSubset o w from fun i hi => (empty i hi).elim)
    exact ⟨t,(space t).mpr ⟨o,ho,ft.1⟩,(rel n t).mpr fun s y sy ny =>
      (used ⟨s,colors.1.1.2 n y a ny na ▸ sy⟩).elim⟩)
  refine ⟨J,fn,fun s hs k hk => ?_⟩
  obtain_dep ⟨a,ha,sa⟩ := inj.1.2.2 s hs
  obtain_dep ⟨Y,inf,fiber⟩ := colors.2 a ha
  obtain_dep ⟨n,hy,kn⟩ := inf.2 k hk
  have hn := inf.1 n hy
  obtain_dep ⟨t,nt⟩ := (fn.2.1 n).mp hn
  exact ⟨n,hn,kn,((rel n t).mp (law n t nt) s a sa (fiber n hy)).symm ▸ nt⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
