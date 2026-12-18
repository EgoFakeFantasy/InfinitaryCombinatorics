import LaverPavedFusion

/-! Collecting dense-set and splitting requirements in the current model. -/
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

section
variable (M : Structure.{u})

set_predicate DenseRequest_d / denseRequest_m (S A T N H D) in M :=
  ⟪∀ q, q ∈ D ↔ q ∈ N ∧ (dense_set_sat_l(A,T,A,H) → barrier_sat_l(S,A,H,q))⟫

set_predicate ColourRequest_d / colourRequest_m (ω A N X y D) in M :=
  ⟪∃ H i, kpair_sat_l(y,H,i) ∧
    ∀ q, q ∈ D ↔ q ∈ N ∧ colour_sat_l(ω,A,H,X,i,q)⟫
end

/-- Collect a countable family of tasks and keep both directions
of the range characterization. -/
theoremₛ collect {l} (hw : M.IsOmega ω) (count : M.CardinalLessOrEqual pairs W ω)
    (φ : BinarySchema l) (ρ : Env M l) (request : M.Domain → M.Domain → Prop)
    (read : ∀ y D, φ.denote ρ y D ↔ request y D)
    (every : ∀ y, M.mem y W → ∃ D, request y D) :
    ∃ G, M.CardinalLessOrEqual pairs G ω ∧
      (∀ y, M.mem y W → ∃ D, M.mem D G ∧ request y D) ∧
      ∀ D, M.mem D G → ∃ y, M.mem y W ∧ request y D := by
  obtain_dep ⟨V,cover⟩ := ZF.collection_exists_d zf φ ρ W (by
    intro y hy
    obtain_dep ⟨D,hD⟩ := every y hy
    exact ⟨D,(read y D).mpr hD⟩)
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ cover
  obtain_dep ⟨G,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨G,small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran,?_,?_⟩
  · intro y hy
    obtain_dep ⟨D,_,e⟩ := fn.2.2 y hy
    exact ⟨D,(ran D).mpr ⟨y,e⟩,(read y D).mp (pick y D e)⟩
  intro D hd
  obtain_dep ⟨y,e⟩ := (ran D).mp hd
  exact ⟨y,fn.input_mem_of_pairMember e,(read y D).mp (pick y D e)⟩

theoremₛ dense_requests (hw : M.IsOmega ω) (pos : order) (m : aux)
    (count : M.CardinalLessOrEqual pairs N ω) (ready : Ready pairs ω S A T N) :
    ∃ G, M.CardinalLessOrEqual pairs G ω ∧ (∀ D, M.mem D G → Solves pairs ω S A N D) ∧
      ∀ H, M.mem H N → ∃ D, M.mem D G ∧ DenseRequest_d M S A T N H D := by
  let ρ := ((((Definable.nilEnv N).push S).push A).push T).push N
  let φ : BinarySchema 4 := {
    code := closedₛ denseRequest_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel H D : φ.denote ρ H D ↔ DenseRequest_d M S A T N H D :=
    readₛ denseRequest_sat_l M Z.1 ((ρ.push H).push D)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,size,every,only⟩ := collect Z hw count φ ρ _ rel (by
    intro H _
    obtainₛ D,law := ⟪q ∈ N | dense_set_sat_l(A,T,A,H) → barrier_sat_l(S,A,H,q)⟫
    exact ⟨D,law⟩)
  refine ⟨G,size,?_,every⟩
  intro D hd
  obtain_dep ⟨H,hn,law⟩ := only D hd
  by_cases dense : Dense_set_d M A T A H
  · exact pave_dense Z hw pos m ready hn dense
      (fun q => (law q).trans (and_congr Iff.rfl ⟨fun h => h dense,fun h _ => h⟩))
  refine ⟨fun q h => ((law q).mp h).1,?_⟩
  intro p hp pn t ht split
  obtain_dep ⟨r,hr,tr,cut⟩ := restrict Z hw pos m hp ht split
  obtain_dep ⟨q,qn,hq,qp,stem,_⟩ := ready.refineTree t p H ((trees Z pos hp).2.1.1 t ht) pn hn
    ⟨r,hr,fun x hx => ((cut x).mp hx).1,tr,fun h => (dense h).elim⟩
  exact ⟨q,hq,qp,stem,paved_self hq ((law q).mpr ⟨qn,fun h => (dense h).elim⟩)⟩

theoremₛ colour_requests (hw : M.IsOmega ω) (pos : order) (m : aux)
    (count : M.CardinalLessOrEqual pairs K ω)
    (closed : ∀ H, M.mem H K → Reflects pairs ω S A H N)
    (hits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → ∀ i, M.mem i ω →
      ∃ n, M.mem n Y ∧ M.mem i n ∧ M.mem n X) :
    ∃ G, M.CardinalLessOrEqual pairs G ω ∧ (∀ D, M.mem D G → Solves pairs ω S A N D) ∧
      ∀ H, M.mem H K → ∀ i, M.mem i ω →
        ∃ D, M.mem D G ∧ ∀ q, M.mem q D ↔ M.mem q N ∧ Colour_d M ω A H X i q := by
  obtainₛ W,prod := ⟪K × ω⟫ using pairs
  have small := ZF.countable_product_l pairs zf hw count
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) prod
  let ρ := ((((Definable.nilEnv N).push ω).push A).push N).push X
  let φ : BinarySchema 4 := {
    code := closedₛ colourRequest_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y D : φ.denote ρ y D ↔ ColourRequest_d M ω A N X y D :=
    readₛ colourRequest_sat_l M Z.1 ((ρ.push y).push D)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,size,every,only⟩ := collect Z hw small φ ρ _ rel (by
    intro y hy
    obtain_dep ⟨H,_,i,_,code⟩ := (prod y).mp hy
    obtainₛ D,law := ⟪q ∈ N | colour_sat_l(ω,A,H,X,i,q)⟫
    exact ⟨D,H,i,code,law⟩)
  refine ⟨G,size,?_,?_⟩
  · intro D hd
    obtain_dep ⟨y,hy,H,i,code,law⟩ := only D hd
    obtain_dep ⟨h,hk,a,ha,pair⟩ := (prod y).mp hy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
    exact pave_colour Z hw pos m (closed _ hk) ha (fun Y hn big => hits Y hn big _ ha) law
  intro H hk i hi
  obtain_dep ⟨y,code⟩ := (pairs).total H i
  obtain_dep ⟨D,hd,h,a,pair,law⟩ := every y ((prod y).mpr ⟨H,hk,i,hi,code⟩)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
  exact ⟨D,hd,law⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
