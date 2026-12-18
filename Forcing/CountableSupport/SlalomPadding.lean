import SlalomCandidates

/-! Padding a small family of possible answers to the allowed width. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Pad_d / pad_m (e f j x) in M :=
  ⟪∀ y z, entry_sat_l(y,j,e) → entry_sat_l(y,z,f) →
    Formula.satisfies_extensionalEq_iff_eq(z,x)⟫

/-- Reindex along an internal injection into the allowed width. -/
theoremₛ candidates (pos : ∃ x, M.mem x m)
    (small : M.CardinalLessOrEqual pairs J k) (fn : M.IsSetFunctionFromTo pairs f J m)
    (dense : ∀ r, M.mem r D → Entry_d M r q V → ∃ p, M.mem p D ∧ Entry_d M p r V ∧
      ∃ y x, Entry_d M y x f ∧ Bounding.Mark_d M H i x p) :
    ∃ t, Possible_d pairs D V H q i k m t := by
  obtain_dep ⟨e,inj⟩ := small
  let ρ := ((Definable.nilEnv f).push e).push f
  let φ : BinarySchema 2 := {
    code := closedₛ pad_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j x : φ.denote ρ j x ↔ Pad_d M e f j x :=
    readₛ pad_sat_l M Z.1 ((ρ.push j).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := k) (Y := m) (by
    intro j _
    by_cases used : ∃ y, Entry_d M y j e
    · obtain_dep ⟨y,yj⟩ := used
      obtain_dep ⟨x,hx,yx⟩ := fn.2.2 y (inj.1.input_mem_of_pairMember yj)
      refine ⟨x,hx,(rel j x).mpr ?_⟩
      intro u z uj uz
      exact fn.1.2 y z x (inj.2 u y j uj yj ▸ uz) yx
    obtain_dep ⟨x,hx⟩ := pos
    exact ⟨x,hx,(rel j x).mpr fun y _ yj => (used ⟨y,yj⟩).elim⟩)
  refine ⟨t,ft,?_⟩
  intro r hr rq
  obtain_dep ⟨p,hp,pr,y,x,yx,mark⟩ := dense r hr rq
  obtain_dep ⟨j,hj,yj⟩ := inj.1.2.2 y (fn.input_mem_of_pairMember yx)
  obtain_dep ⟨z,_,jz⟩ := ft.2.2 j hj
  exact ⟨p,hp,pr,j,x,((rel j z).mp (law j z jz) y x yj yx).symm ▸ jz,mark⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
