import Formalizations.UniversalNull.KeyTube
import Formalizations.UniversalNull.TensorRegular

/-! Product boxes in the packed random input, and the restriction of a
single coordinate. No global product measure is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

section
variable (M : Structure.{u})
set_predicate TrackIn_d / trackIn_m (w P J c u A) in M :=
  ⟪∀ x ∈ P, tape_sat_l(w,J,c,w,u,x) → x ∈ A⟫
set_predicate Subregion_d / subregion_m (w P J c U A I) in M :=
  ⟪∀ u, u ∈ I ↔ u ∈ U ∧ TrackIn_d(w,P,J,c,u,A)⟫
set_predicate TrackBox_d / trackBox_m (w P J Q U) in M :=
  ⟪∀ u, u ∈ U ↔ u ∈ P ∧ ∀ c A, entry_sat_l(c,A,Q) → TrackIn_d(w,P,J,c,u,A)⟫
end

include Z in
theoremₛ subregion (w P J c U A : M.Domain) : ∃ I, Subregion_d M w P J c U A I := by
  obtainₛ I,cut := ⟪u ∈ U | trackIn_sat_l(w,P,J,c,u,A)⟫
  exact ⟨I,cut⟩

include Z in
theoremₛ track_box (w P J Q : M.Domain) : ∃ U, TrackBox_d M w P J Q U := by
  obtainₛ U,cut := ⟪u ∈ P | ∀ c A, entry_sat_l(c,A,Q) → trackIn_sat_l(w,P,J,c,u,A)⟫
  exact ⟨U,cut⟩

include Z hw py index

theoremₛ track_in (hc : M.mem c E) (hx : M.mem x P) (tx : Tape_d M w J c w u x) :
    TrackIn_d M w P J c u A ↔ M.mem x A :=
  ⟨fun h => h x hx tx,fun h y hy ty => (track_eq Z hw py index hc hx hy tx ty) ▸ h⟩

theoremₛ track_decided (hn : M.mem n w)
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i n → ∀ k, Bit_d M J c i w k → M.mem k r)
    (hc : M.mem c E) (dec : Decided_d M P A n)
    (hu : TrackIn_d M w P J c u A) (ag : Agree_d M r u v) :
    TrackIn_d M w P J c v A := by
  intro y hy ty
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
  exact dec x (hu x hx tx) y hy (track_agree Z hw index hn bound hc tx ty ag)

include fe

theoremₛ subregion_clopen (hc : M.mem c E) (cu : Clopen_d M w P U)
    (ca : Clopen_d M w P A) (reg : Subregion_d M w P J c U A I) : Clopen_d M w P I := by
  obtain_dep ⟨m,hm,d⟩ := ca.2
  obtain_dep ⟨r,hr,bound⟩ := tracks_bound Z hw fe index hm
  obtain_dep ⟨T',cut⟩ := subregion Z w P J c P A
  have cl : Clopen_d M w P T' := by
    refine ⟨fun x h => ((cut x).mp h).1,r,hr,?_⟩
    intro x hx y hy ag
    exact (cut y).mpr ⟨hy,track_decided Z hw py index hm bound hc d ((cut x).mp hx).2 ag⟩
  refine clopen_inter Z hw cu cl ?_
  intro x
  rw [reg x,cut x]
  exact ⟨fun h => ⟨h.1,cu.1 x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theoremₛ box_clopen (row : CellRow_d pairs w P E Q)
    (box : TrackBox_d M w P J Q U) : Clopen_d M w P U := by
  obtain_dep ⟨H,_,ff⟩ := row.1
  obtainₛ I,ran := ⟪ranₛ(Q)⟫
  have send : fn Q E I := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro c hc
    obtain_dep ⟨A,hA,ca⟩ := ff.2.2 c hc
    exact ⟨A,(ran A).mpr ⟨c,ca⟩,ca⟩
  have fi := ZF.finite_image_l pairs zf hw fe send (by
    intro A ha
    obtain_dep ⟨c,ca⟩ := (ran A).mp ha
    exact ⟨c,ff.input_mem_of_pairMember ca,ca⟩)
  have cl A (ha : M.mem A I) : Clopen_d M w P A := by
    obtain_dep ⟨c,ca⟩ := (ran A).mp ha
    obtain_dep ⟨k,hk,n,hn,a,_,cell⟩ := row.2.1 c A ca
    exact cell_clopen Z hw py hk hn cell
  obtain_dep ⟨m,hm,dec⟩ := decide_family Z hw fi cl
  obtain_dep ⟨r,hr,bound⟩ := tracks_bound Z hw fe index hm
  refine ⟨fun x h => ((box x).mp h).1,r,hr,?_⟩
  intro x hx y hy ag
  refine (box y).mpr ⟨hy,?_⟩
  intro c A ca
  exact track_decided Z hw py index hm bound (ff.input_mem_of_pairMember ca)
    (dec A ((ran A).mpr ⟨c,ca⟩)) (((box x).mp hx).2 c A ca) ag

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
