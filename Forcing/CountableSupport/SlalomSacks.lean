import SlalomSentence
import BoundSentence
import WeakIteration

/-! The Sacks property from the Laver property and bounding. -/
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

section
variable (I : kpair_convention_l.Interpretation M)

/-- All slaloms with the prescribed positive width, allowing the
finite alphabets containing their values to vary with the slalom. -/
set_predicate Reservoir_d / reservoir_m (w h Y) in M using I :=
  ⟪∀ s, s ∈ Y ↔ ∃ a, positive_sat_l(w,a) ∧ fits_sat_l(w,a,h,s)⟫

set_predicate Stock_d / stock_m (w Y) in M using I :=
  ⟪∃ h, budget_sat_l(w,h) ∧ Reservoir_d(w,h,Y)⟫

set_predicate Traces_d / traces_m (w Y) in M using I :=
  ⟪∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → ∃ s ∈ Y, f ⊆ s⟫
end

theoremₛ reservoir (w h : M.Domain) : ∃ Y, Reservoir_d pairs w h Y := by
  obtainₛ P,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtainₛ Y,law := ⟪s ∈ Q | ∃ a, positive_sat_l(w,a) ∧ fits_sat_l(w,a,h,s)⟫ using pairs
  refine ⟨Y,fun s => (law s).trans ⟨And.right,?_⟩⟩
  rintro ⟨a,fa,fit⟩
  exact ⟨(pow s).mpr (typed_sub Z prod fit.1),a,fa,fit⟩

/-- Pointwise bounding supplies an old alphabet for each new real.
Apply the Laver property to this alphabet and the *given* old width.
Both witnesses live in the same extension of the same ground. -/
theoremₛ traces {N : Structure.{u}} (C : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (all : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (space : M.IsFunctionSpace pairs F w w) (family : Tests_d pairs w X)
    (stock : Stock_d pairs w Y) (cof : Bounding.Cofinal_d (pairing C) (e w) (e F))
    (capt : Captured_d (pairing C) (e w) (e X)) :
    Traces_d (pairing C) (e w) (e Y) := by
  obtain_dep ⟨h,width,mem⟩ := stock
  intro f hf
  obtain_dep ⟨b,hb,lt⟩ := cof.2 f hf
  obtain ⟨a,ha,rfl⟩ := (all F b).mp hb
  have fa := (space a).mp ha
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  have pos : Positive_d pairs w a := by
    refine ⟨fa,?_⟩
    intro i m im
    obtain_dep ⟨x,_,ix⟩ := hf.2.2 (e i) ((image_member_l e inj all).mpr (fa.input_mem_of_pairMember im))
    obtain ⟨y,hy,_⟩ := (all m x).mp (lt _ _ _ ix ((edge i m a).mp im))
    exact ⟨y,hy⟩
  obtain_dep ⟨W,sp⟩ := Narrow.space Z w a h
  have entry := (family a W).mpr ⟨pos,h,width,sp⟩
  obtain_dep ⟨s,hs,sub⟩ := capt _ _ ((edge a W X).mp entry) f hf lt
  obtain ⟨g,hg,rfl⟩ := (all W s).mp hs
  exact ⟨e g,(image_member_l e inj all).mpr ((mem g).mpr ⟨a,pos,(sp g).mp hg⟩),sub⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
