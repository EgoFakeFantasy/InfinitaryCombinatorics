import Formalizations.UniversalNull.SwitchedReading
import Formalizations.UniversalNull.KernelMarks

/-! Cutting the transformed digit function at each threshold sends the old cut to its Boolean image intersected with the mask. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable (tab : Pricing.Table_d M w A B T) (hx : M.mem x A)

    (alg : Cba_d pairs B S z) (hom : Bh_d pairs B S z B S z h)
    (mapped : Pricing.Table_d M w A B U)
    (marks : ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y,
      Mark_d M U x n k Y ↔ ∃ X, Mark_d M T x n k X ∧ ent X Y h)
    (wb : M.mem W B) (sw : SwitchedTable_d pairs w A B S z W U Q)
    (hn : M.mem n w) (cuts : DigitCuts_d pairs w B S z T x n V)

include alg hom wb in
theoremₛ restricted_graph (ff : fn V n B) :
    ∃ L, fn L n B ∧ ∀ i d, ent i d L ↔
      ∃ p q, ent i p V ∧ ent p q h ∧ Meet_d pairs B S q W d := by
  obtainₛ G,fg,cg := ⟪h ∘ V⟫ via ff, hom.function
  obtainₛ L,fl,law := ⟪i ∈ n ↦ d ∈ B | ∃ q, entry_sat_l(i,q,G) ∧ BooleanZF.meet_sat_d(B,S,q,W,d)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨q,hq,iq⟩ := fg.2.2 _ hi
    obtain_dep ⟨d,m⟩ := alg.meet _ _ hq wb
    exact ⟨d,q,iq,m⟩
  case unique =>
    rintro i _ x y ⟨q,iq,m⟩ ⟨r,ir,m'⟩
    obtain rfl := fg.1.2 _ _ _ iq ir
    exact m.unique_l pairs alg.order m'
  case bound => exact fun _ _ _ ⟨_,_,m⟩ => m.1
  refine ⟨L,fl,?_⟩
  intro i d
  apply (law i d).trans
  constructor
  · rintro ⟨_,q,iq,m⟩
    obtain_dep ⟨_,p,ip,pq⟩ := (cg _ _).mp iq
    exact ⟨p,q,ip,pq,m⟩
  rintro ⟨p,q,ip,pq,m⟩
  have hi := ff.input_mem_of_pairMember ip
  exact ⟨hi,q,(cg _ _).mpr ⟨hi,p,ip,pq⟩,m⟩

include hw tab hx alg hom mapped marks wb sw hn cuts in
theoremₛ acted_cuts :
    ∃ L, DigitCuts_d pairs w B S z Q x n L ∧ ∀ i d, ent i d L ↔
      ∃ p q, ent i p V ∧ ent p q h ∧ Meet_d pairs B S q W d := by
  obtain_dep ⟨L,fl,law⟩ := restricted_graph Z alg hom wb cuts.1
  refine ⟨L,⟨fl,?_⟩,law⟩
  intro i d id k hk Y hy my
  obtain_dep ⟨p,q,ip,pq,m⟩ := (law _ _).mp id
  obtain_dep ⟨R,hr,mr,_⟩ := mapped _ hx _ hn _ hk
  obtain_dep ⟨X,mx,xr⟩ := (marks _ hx _ hn _ hk _).mp mr
  have hb := mark_mem tab hx hn hk mx
  have hq := hom.function.output_mem_of_pairMember pq
  have act := (sw.2 _ hx _ hn _ hk _ _ mr my).2
  obtain ⟨up,lo⟩ := cuts.2 _ _ ip _ hk _ hb mx
  constructor
  · intro ik
    apply states_test Z hw alg.toBoolean_d hy m.1
    intro G st yg
    have yes : M.mem W G := Classical.byContradiction fun no => ((act _ st).2 no).mp yg _ ik
    have rg := ((act _ st).1 yes).mp yg
    have rq := hom.mono_l pairs alg.toBoolean_d alg.toBoolean_d xr pq (up ik)
    exact (st.2.2.1 _ hq _ wb _ m).mpr ⟨st.2.1 _ rg _ hq rq,yes⟩
  intro ik
  obtain_dep ⟨l,a⟩ := alg.meet _ _ hy m.1
  suffices l = z from this ▸ a
  apply Classical.byContradiction
  intro nz
  obtain_dep ⟨G,st,lg⟩ := state_through Z hw ((boolean_iff Z).mpr alg.toBoolean_d).1 a.1 nz
  obtain ⟨yg,dg⟩ := (st.2.2.1 _ hy _ m.1 _ a).mp lg
  obtain ⟨qg,wg⟩ := (st.2.2.1 _ hq _ wb _ m).mp dg
  have zero := hom.meet _ _ _ _ _ _ xr pq hom.zero (lo ik)
  exact st.1.2.1 ((st.2.2.1 _ hr _ hq _ zero).mpr ⟨((act _ st).1 wg).mp yg,qg⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
