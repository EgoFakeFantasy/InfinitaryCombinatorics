import PureLetters

/-! From predense pure decisions to one row of the required slalom. -/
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
private set_predicate Listed_d / listed_m (D V H i F j x) in M :=
  ⟪∃ r, entry_sat_l(j,r,F) ∧ decides_sat_l(D,V,H,i,x,r)⟫

/-- A cover indexed by an arbitrary small set, allowing repetitions
and overlap. Only predensity below q is needed. -/
theoremₛ cover_word (tab : Bounding.Table M w D V H)
    (valid : Valid M a H) (fa : Positive_d pairs w a)
    (im : Entry_d M i m a) (id' : M.mem i d)
    (fn : M.IsSetFunctionFromTo pairs F J D) (small : M.CardinalLessOrEqual pairs J k)
    (read : ∀ j r, Entry_d M j r F → Reads_d M D V H d r)
    (dense : ∀ r, M.mem r D → Entry_d M r q V → ∃ j t, Entry_d M j t F ∧
      ∃ p, M.mem p D ∧ Entry_d M p r V ∧ Entry_d M p t V) :
    ∃ t, Possible_d pairs D V H q i k m t := by
  let ρ := (((((Definable.nilEnv w).push D).push V).push H).push i).push F
  let φ : BinarySchema 5 := {
    code := closedₛ listed_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j x : φ.denote ρ j x ↔ Listed_d M D V H i F j x :=
    readₛ listed_sat_l M Z.1 ((ρ.push j).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,hf,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := J) (Y := m) (by
    intro j hj
    obtain_dep ⟨r,hr,jr⟩ := fn.2.2 j hj
    obtain_dep ⟨x,yes⟩ := read j r jr i id'
    obtain_dep ⟨t,_,_,mark⟩ := yes r hr (tab.refl r hr)
    exact ⟨x,valid t i x mark m im,(rel j x).mpr ⟨r,jr,yes⟩⟩)
  apply candidates Z (fa.2 i m im) small hf
  intro r hr rq
  obtain_dep ⟨j,t,jt,p,hp,pr,pt⟩ := dense r hr rq
  obtain_dep ⟨x,_,jx⟩ := hf.2.2 j (fn.input_mem_of_pairMember jt)
  obtain_dep ⟨b,jb,yes⟩ := (rel j x).mp (pick j x jx)
  have eq := fn.1.2 j b t jb jt
  subst b
  obtain_dep ⟨s,hs,sp,mark⟩ := yes p hp pt
  exact ⟨s,hs,tab.trans s p r hs hp hr sp pr,j,x,jx,mark⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
