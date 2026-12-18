import SlalomHull
import BoundDiagonal

/-! A fixed ground slalom for all switch choices in the countable hull. -/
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

theoremₛ enlarge (pos : Positive_d pairs ω a) (width : Budget_d pairs ω u)
    (room : Room pairs u h) (fit : Fits_d pairs ω a u g) : Fits_d pairs ω a h g := by
  refine ⟨fit.1,?_⟩
  intro i r m ir im
  obtain_dep ⟨k,_,ik⟩ := width.1.1.2.2 i (pos.1.input_mem_of_pairMember im)
  obtain_dep ⟨l,hl⟩ := width.1.2 i k ik
  obtain_dep ⟨t,ft⟩ := fit.2 i k m ik im
  let ρ := ((((Definable.nilEnv i).push i).push g).push k).push m
  let φ : BinarySchema 4 := {
    code := closedₛ lists_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest }
  have rel j v : φ.denote ρ j v ↔ Lists_d pairs i g k m v :=
    readₛ lists_sat_l pairs Z.1 ((ρ.push j).push v) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest
  exact pack Z (pos.2 i m im) (room i k r ik ir) φ ρ
    (fun j _ => ⟨t,ft.1,(rel j t).mpr ft⟩)
    (fun x ix => ⟨l,hl,fun b hb => ((rel l b).mp hb).2 x ix⟩)

/-- A single predictor covers the first choice from the beginning and
covers each envelope in the countable hull from some point on. -/
theoremₛ hull_bound (hw : M.IsOmega ω) (pos : Positive_d pairs ω a)
    (width : Budget_d pairs ω u) (room : Room pairs u h₁) (space : Space_d pairs ω a u W)
    (count : M.CardinalLessOrEqual pairs N ω) (hg : M.mem g W) :
    ∃ h, Fits_d pairs ω a h₁ h ∧ M.MemberSubset g h ∧
      ∀ f, M.mem f W → M.mem f N → ∃ k, M.mem k ω ∧ Tail_d M ω k f h := by
  obtain_dep ⟨F,fn,first,each⟩ := Bounding.slot_sequence Z hw count hg
  obtain_dep ⟨h,hh,window⟩ := diagonal Z hw pos width room fn (fun f => (space f).mp)
  refine ⟨h,hh,?_,?_⟩
  · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    have ord := hw.isOrdinal kp
    intro c hc
    have graph := ((space g).mp hg).1
    obtain_dep ⟨i,x,ix⟩ := graph.1 c hc
    have ig : Entry_d M i x g := ⟨c,ix,hc⟩
    obtain_dep ⟨k,hk,ik⟩ := width.1.1.2.2 i (graph.2 i x ig).1
    have ok : M.mem o k := by
      rcases ord.compare_eq_l Z.1 ho hk with eq | ok | ko
      · obtain_dep ⟨v,hv⟩ := width.1.2 i k ik
        exact (empty v (eq.symm ▸ hv)).elim
      · exact ok
      exact (empty k ko).elim
    obtain_dep ⟨p,px,hp⟩ := window o g (first o ho empty) i k x ik ok ig
    exact kpair_unique_l M Z.1 px ix ▸ hp
  intro f hf nf
  obtain_dep ⟨j,hj,jf⟩ := each f hf nf
  obtain_dep ⟨k,hk,late⟩ := width.2 j hj
  refine ⟨k,hk,?_⟩
  intro i hi ik x ix
  obtain_dep ⟨d,_,id,jd⟩ := late i hi ik
  exact window j f jf i d x id jd ix

include Z in
/-- The new slalom agrees with the current one up to l and is
absorbed by the chosen envelope on the rest. -/
theorem combine (hw : M.IsOmega ω) (typed : Typed_d M ω f)
    (gh : M.MemberSubset g h) (agree : Bounding.Agrees_d M l f g)
    (tail : Tail_d M ω l f v) (hl : M.mem l ω) (nl : M.mem n l)
    (major : Tail_d M ω n v h) : M.MemberSubset f h := by
  intro p hp
  obtain_dep ⟨i,x,ix⟩ := typed.1 p hp
  have hit : Entry_d M i x f := ⟨p,ix,hp⟩
  have hi := (typed.2 i x hit).1
  have out : Entry_d M i x h := by
    by_cases il : M.mem i l
    · obtain_dep ⟨c,pair,hc⟩ := agree i il x hit
      exact ⟨c,pair,gh c hc⟩
    exact major i hi (fun h => il (((hw.isOrdinal kp).mem hl).transitive n nl i h))
      x (tail i hi il x hit)
  obtain_dep ⟨q,qx,hq⟩ := out
  exact kpair_unique_l M Z.1 qx ix ▸ hq

end Narrow

end InfinitaryCombinatorics.CountableSupport
