import LaverGuard

/-! A club reflecting all pure Laver choices and their digit sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

open YesMetaZFC.SetTheory.ZFC

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate TableTag_d / tableTag_m (ω A l p H Y) in M using I :=
  ⟪∃ t i, kpair_sat_l(l,t,i) ∧ options_sat_l(ω,A,H,p,t,i,Y)⟫

set_predicate StartTag_d / startTag_m (ω A l p H q) in M using I :=
  ⟪∃ t i, kpair_sat_l(l,t,i) ∧ start_sat_l(ω,A,H,p,t,i,q)⟫

set_predicate StopTag_d / stopTag_m (ω A l p H q) in M using I :=
  ⟪∃ t i, kpair_sat_l(l,t,i) ∧ stop_sat_l(ω,A,H,p,t,i,q)⟫
end

/-- Only two arguments must come from the hull. The finite sequence
and the integer form one label from a countable space. -/
theoremₛ guard_club (hw : M.IsOmega ω) (pos : order) (inc : M.MemberSubset A U)
    (reals : ∀ Y, M.MemberSubset Y ω → M.mem Y U) :
    ∃ C, Cc_club_d pairs ω U C ∧
      ∀ N, M.mem N C → Ready pairs ω S A T N ∧
        ∀ H, M.mem H N → Reflects pairs ω S A H N := by
  have refl := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)
  have small := ZF.countable_fseq_l pairs zf hw refl ((read Z _ _ _).mp pos.1).1
  obtainₛ W,prod := ⟪S × ω⟫ using pairs
  have size := ZF.countable_product_l pairs zf hw small refl prod
  let ρ := ((Definable.nilEnv ω).push ω).push A
  let φ : UnarySchema (2+1+2) := {
    code := closedₛ tableTag_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have table l p H q : φ.denote (((ρ.push l).push p).push H) q ↔ TableTag_d pairs ω A l p H q :=
    readₛ tableTag_sat_l pairs Z.1 ((((ρ.push l).push p).push H).push q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ψ : UnarySchema (2+1+2) := {
    code := closedₛ startTag_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have start l p H q : ψ.denote (((ρ.push l).push p).push H) q ↔ StartTag_d pairs ω A l p H q :=
    readₛ startTag_sat_l pairs Z.1 ((((ρ.push l).push p).push H).push q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let θ : UnarySchema (2+1+2) := {
    code := closedₛ stopTag_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have stop l p H q : θ.denote (((ρ.push l).push p).push H) q ↔ StopTag_d pairs ω A l p H q :=
    readₛ stopTag_sat_l pairs Z.1 ((((ρ.push l).push p).push H).push q)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C,hc,r⟩ := club Z hw pos inc
  obtain_dep ⟨D,hd,first⟩ := labelled_club pairs Z hw size hc φ ρ
  obtain_dep ⟨E,he,second⟩ := labelled_club pairs Z hw size hd ψ ρ
  obtain_dep ⟨G,hg,third⟩ := labelled_club pairs Z hw size he θ ρ
  refine ⟨G,hg,?_⟩
  intro N hn
  obtain ⟨ne,b⟩ := third N hn
  obtain ⟨nd,a⟩ := second N ne
  obtain ⟨nc,t⟩ := first N nd
  refine ⟨r N nc,?_⟩
  intro H hn
  constructor
  · intro p _ pn x hx i hi
    obtain_dep ⟨l,pair⟩ := (pairs).total x i
    obtain_dep ⟨Y,law⟩ := options Z ω A H p x i
    obtain_dep ⟨q,qn,key⟩ := t l p H ((prod l).mpr ⟨x,hx,i,hi,pair⟩) pn hn
      ⟨Y,reals Y (fun n h => ((law n).mp h).1),(table l p H Y).mpr ⟨x,i,pair,law⟩⟩
    obtain_dep ⟨u,j,code,hit⟩ := (table l p H q).mp key
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
    exact ⟨q,qn,hit⟩
  · rintro p _ pn x hx i hi ⟨s,h⟩
    obtain_dep ⟨l,pair⟩ := (pairs).total x i
    obtain_dep ⟨q,qn,key⟩ := a l p H ((prod l).mpr ⟨x,hx,i,hi,pair⟩) pn hn
      ⟨s,inc s h.1,(start l p H s).mpr ⟨x,i,pair,h⟩⟩
    obtain_dep ⟨u,j,code,hit⟩ := (start l p H q).mp key
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
    exact ⟨q,qn,hit⟩
  rintro p _ pn x hx i hi ⟨s,h⟩
  obtain_dep ⟨l,pair⟩ := (pairs).total x i
  obtain_dep ⟨q,qn,key⟩ := b l p H ((prod l).mpr ⟨x,hx,i,hi,pair⟩) pn hn
    ⟨s,inc s h.1,(stop l p H s).mpr ⟨x,i,pair,h⟩⟩
  obtain_dep ⟨u,j,code,hit⟩ := (stop l p H q).mp key
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
  exact ⟨q,qn,hit⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
