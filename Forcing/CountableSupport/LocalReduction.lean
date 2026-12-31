import LocalDigits
import WidthMaps

/-! The localization Galois–Tukey reduction for arbitrary divergent widths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X v R : M.Domain}

open InternalRelation

variable {P Q : M.Domain → Prop} {R' : M.Domain → M.Domain → Prop}
def localization (I : kpair_convention_l.Interpretation M) (w : M.Domain)
    (P : M.Domain → Prop) (R : M.Domain → M.Domain → Prop) : InternalRelation M :=
  ⟨fun f => M.IsSetFunctionFromTo I f w w,P,R⟩

/-- If h tends to infinity then the h-localization system reduces
to the k-system for every k. A single pair of internal maps works
for all reals and slaloms of the model. -/
theoremₛ local_reduction (hw : M.IsOmega w)
    (fh : M.IsSetFunctionFromTo pairs h w w) (fk : M.IsSetFunctionFromTo pairs k w w)
    (grow : Diverges M w h) (capture : ∀ f s, R' f s ↔ Captures M w f s)
    {Y} (src : ∀ s, M.mem s X ↔ P s) (tgt : ∀ s, M.mem s Y ↔ Q s)
    (introSlot : ∀ r, M.IsSetRelationOn pairs r w → Bounded pairs w h r → P r)
    (elimSlot : ∀ s, Q s → Bounded pairs w k s) :
    (localization pairs w P R').Reduces (localization pairs w Q R') pairs := by
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨L,J,plan⟩ := blocks Z hw fh fk grow
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((Definable.nilEnv w).push E).push L
  let φ : BinarySchema 2 := {
    code := closedₛ codeRun_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f g : φ.denote ρ f g ↔ CodeRun_d M E L f g :=
    readₛ codeRun_sat_l M Z.1 ((ρ.push f).push g)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,enc⟩ := select_map Z φ ρ space space rel
    (fun _ => code_prefixes Z hw code plan.lengths)
  let ρ := (((Definable.nilEnv w).push w).push E).push J
  let φ : BinarySchema 3 := {
    code := closedₛ unpack_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s r : φ.denote ρ s r ↔ Unpack_d M w E J s r :=
    readₛ unpack_sat_l M Z.1 ((ρ.push s).push r)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,dec⟩ := select_map Z φ ρ tgt src rel (by
    intro s hs
    obtain_dep ⟨r,graph,read⟩ := unpack Z (w := w) E J s
    exact ⟨r,introSlot r graph (bounded_unpack Z hw code plan fh (elimSlot s hs) read),read⟩)
  refine ⟨a,b,fa,fb,?_⟩
  intro f g s r ff _ fg sr hit
  obtain_dep ⟨u,fu,ffu⟩ := fa.2 f ff
  obtain_dep ⟨_,_,fn⟩ := fa.1
  have eq := fn.1.2 f u g ffu fg
  subst u
  exact (capture f r).mpr (capture_unpack Z hw plan fu (enc f g fg)
    (dec s r sr) ((capture g s).mp hit))

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
