import WidthSupport
import InternalTukey

/-! Actual internal Tukey morphisms, one via finite words,
the other via singletons on the increasing positive support. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open Miller
variable {w h E L J H s i t f A y j X k : M.Domain}

open InternalRelation
variable {P : M.Domain → Prop} {R : M.Domain → M.Domain → Prop}

/-- A map obtained by internal choice on the entire domain. -/
theoremₛ select_map {Q : M.Domain → Prop} {Y} {n : Nat} (φ : BinarySchema n) (ρ : Env M n)
    (src : ∀ x, M.mem x X ↔ P x) (tgt : ∀ y, M.mem y Y ↔ Q y)
    (rel : ∀ x y, φ.denote ρ x y ↔ R x y) (total : ∀ x, P x → ∃ y, Q y ∧ R x y) :
    ∃ f, Maps pairs P Q f ∧ ∀ x y, Entry_d M x y f → R x y := by
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := Y) (by
    intro x hx
    obtain_dep ⟨y,hy,r⟩ := total x ((src x).mp hx)
    exact ⟨y,(tgt y).mpr hy,(rel x y).mpr r⟩)
  refine ⟨f,⟨⟨X,Y,fn⟩,fun x hx => ?_⟩,fun x y xy => (rel x y).mp (law x y xy)⟩
  obtain_dep ⟨y,hy,xy⟩ := fn.2.2 x ((src x).mpr hx)
  exact ⟨y,(tgt y).mp hy,xy⟩

def comparison (I : kpair_convention_l.Interpretation M) (w : M.Domain)
    (P : M.Domain → Prop) (R : M.Domain → M.Domain → Prop) : InternalRelation M :=
  ⟨P,fun g => M.IsSetFunctionFromTo I g w w,R⟩

def functions (I : kpair_convention_l.Interpretation M) (w : M.Domain)
    (R : M.Domain → M.Domain → Prop) :=
  comparison I w (fun f => M.IsSetFunctionFromTo I f w w) R

theoremₛ to_functions (hw : M.IsOmega w)
    (diff : ∀ f g, R f g ↔ ¬ Stem.Matches_d M w f g)
    (width : M.IsSetFunctionFromTo pairs h w w) (src : ∀ s, M.mem s X ↔ P s)
    (bound : ∀ s, P s → Bounded pairs w h s) :
    (comparison pairs w P R).Reduces (functions pairs w R) pairs := by
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨J,H,p⟩ := plan Z hw
  obtainₛ Y,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((((Definable.nilEnv w).push w).push E).push J).push H).push h
  let φ : BinarySchema 5 := {
    code := closedₛ encode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Encode_d pairs w E J H h i x :=
    readₛ encode_sat_l pairs Z.1 ((ρ.push i).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,enc⟩ := select_map Z φ ρ src space rel
    (fun s hs => encode Z hw p code width (bound s hs))
  let ρ := (((((Definable.nilEnv w).push w).push E).push J).push H).push h
  let φ : BinarySchema 5 := {
    code := closedₛ project_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Project_d pairs w E J H h i x :=
    readₛ project_sat_l pairs Z.1 ((ρ.push i).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,proj⟩ := select_map Z φ ρ space space rel
    (fun _ => project_real Z hw p code width)
  refine ⟨a,b,fa,fb,fun s u f v _ _ su fv no => ?_⟩
  exact (diff _ _).mpr fun h => (diff _ _).mp no (agreement Z hw (enc _ _ su) (proj _ _ fv) h)

theoremₛ of_functions (hw : M.IsOmega w)
    (diff : ∀ f g, R f g ↔ ¬ Stem.Matches_d M w f g) (pos : Positive_d M w h)
    (tgt : ∀ s, M.mem s X ↔ P s)
    (slots : ∀ {U D s}, Enumeration pairs w h U D → M.IsSetFunctionFromTo pairs s U w → P s) :
    (functions pairs w R).Reduces (comparison pairs w P R) pairs := by
  obtain_dep ⟨U,D,seq⟩ := enumeration Z hw pos
  obtainₛ Y,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (Definable.nilEnv w).push D
  let φ : BinarySchema 1 := {
    code := closedₛ spread_m (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Spread_d M D i x :=
    readₛ spread_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,out⟩ := select_map Z φ ρ space tgt rel (by
    intro f fn
    obtain_dep ⟨s,fs,r⟩ := spread Z seq fn
    exact ⟨s,slots seq fs,r⟩)
  let ρ := (Definable.nilEnv w).push D
  let φ : BinarySchema 1 := {
    code := closedₛ pull_m (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Pull_d M D i x :=
    readₛ pull_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,back⟩ := select_map Z φ ρ space space rel (fun _ => pull Z seq)
  refine ⟨a,b,fa,fb,fun f s g r _ _ fs gr no => ?_⟩
  exact (diff _ _).mpr fun h => (diff _ _).mp no
    (spread_agreement Z hw seq (out _ _ fs) (back _ _ gr) h)

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
