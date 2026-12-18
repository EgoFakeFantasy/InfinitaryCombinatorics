import SlalomSelectors

/-! Breaking the dependence of the switching time on the next predictor by diagonalization. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Delayed_d / delayed_m (ω B C D V H W q g G u₀ j f) in M :=
  ⟪∃ l ∈ ω, j ∈ l ∧ available_sat_l(ω,B,C,D,V,H,W,q,g,G,l,f) ∧
    ∀ i ∈ ω, i ∉ l → ∀ d, entry_sat_l(i,d,u₀) → j ∈ d⟫

/-- At request j first pass a threshold beyond which the jth term
is always in the diagonal window. Only then choose the option for
that length. Thus the single envelope covers tails with arbitrarily
large switching lengths, even if the widths grow very slowly. -/
theoremₛ envelope (hw : M.IsOmega ω) (pos : Positive_d pairs ω A₀)
    (width : Budget_d pairs ω u₀) (room : Room pairs u₀ v₀)
    (good : ∀ f, M.mem f W → Fits_d pairs ω A₀ u₀ f)
    (cover : ∀ z, Fits_d pairs ω A₀ v₀ z → ∃ h, M.mem h W₀ ∧ M.MemberSubset z h)
    (choices : ∀ l, M.mem l ω → ∃ f, Available_d M ω B C D V H W q g G l f) :
    ∃ h, Envelope_d M ω B C D V H W q g G W₀ h := by
  let ρ := (((((((((((Definable.nilEnv ω).push ω).push B).push C).push D).push V).push H).push W).push q).push g).push G).push u₀
  let φ : BinarySchema 11 := {
    code := closedₛ delayed_m (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j f : φ.denote ρ j f ↔ Delayed_d M ω B C D V H W q g G u₀ j f :=
    readₛ delayed_sat_l M Z.1 ((ρ.push j).push f)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := W) (by
    intro j hj
    obtain_dep ⟨n,hn,late⟩ := width.2 j hj
    obtain_dep ⟨l,hl,jl,nl⟩ := above_two Z hw hj hn
    obtain_dep ⟨f,r,opt,active⟩ := choices l hl
    refine ⟨f,opt.2.1,(rel j f).mpr ⟨l,hl,jl,⟨r,opt,active⟩,?_⟩⟩
    intro i hi il d id
    obtain_dep ⟨k,_,ik,jk⟩ := late i hi
      (fun h => il (((hw.isOrdinal kp).mem hl).transitive n nl i h))
    exact width.1.1.1.2 i k d ik id ▸ jk)
  obtain_dep ⟨z,hz,window⟩ := diagonal Z hw pos width room fn good
  obtain_dep ⟨h,hh,sub⟩ := cover z hz
  refine ⟨h,hh,?_⟩
  intro j hj
  obtain_dep ⟨f,_,jf⟩ := fn.2.2 j hj
  obtain_dep ⟨l,hl,jl,available,late⟩ := (rel j f).mp (sel j f jf)
  refine ⟨l,hl,jl,f,available,?_⟩
  intro i hi il x ix
  obtain_dep ⟨k,_,ik⟩ := width.1.1.2.2 i hi
  obtain_dep ⟨c,pair,hc⟩ := window j f jf i k x ik (late i hi il k ik) ix
  exact ⟨c,pair,sub c hc⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
