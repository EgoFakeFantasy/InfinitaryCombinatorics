import Formalizations.UniversalNull.QuietCell
import Formalizations.UniversalNull.GridAvoid

/-! Use the adjoint of the complete track embedding to extract a tail bound over any surviving condition. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Birth
variable (part : PositivePart_d M D V z I J)

variable (M : Structure.{u}) in
set_predicate QuietOn_d / quietOn_m (w P B R b X V Φ Ψ I G n d) in M :=
  ⟪∀ m ∈ w, n ⊆ m → ∀ a ∈ P, ∀ U p i j v, CantorMass.tube_sat_l(P,m,a,U) →
    majorityWitness_sat_l(B,R,b,w,X,U,p) → entry_sat_l(p,i,Φ) → entry_sat_l(U,j,Ψ) →
    entry_sat_l(j,v,G) → ∀ r ∈ I, entry_sat_l(r,d,V) → entry_sat_l(r,i,V) → ¬ entry_sat_l(r,v,V)⟫

include hw py onto bs stage part in
theoremₛ quiet_track (track : TrackMap_d pairs w P h D V z Φ Ψ G)
    (xi : ent X i G) (hy : M.mem y I) (avoid : ∀ s, M.mem s I → ent s y V → ¬ ent s i V) :
    ∃ n d, M.mem n w ∧ M.mem d I ∧ ent d y V ∧ QuietOn_d M w P B R b X V Φ Ψ I G n d := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  obtain_dep ⟨Q,pr,law⟩ := positive_projection Z ba ba track.1 track.2.1.2 part.1 part.1
  obtain_dep ⟨Y,hy',yy⟩ := pr.1.2.2 _ hy
  have hx := track.1.function.input_mem_of_pairMember xi
  have yd := ((part.1 _).mp hy').1
  have dis : Meet_d pairs D V X Y z := by
    obtain_dep ⟨t,m⟩ := ba.meet X Y hx yd
    suffices t = z from this ▸ m
    apply Classical.byContradiction
    intro ne
    obtain ⟨tx,ty⟩ := meet_bounds_d pairs ba.order m
    obtain_dep ⟨s,hs,sy,st⟩ := pr.2.2.2 _ _ yy _ ((part.1 _).mpr ⟨m.1,ne⟩) ty
    exact avoid _ hs sy ((((law _ _).mp st).2.2.2 _ _ xi).mpr tx)
  obtain_dep ⟨n,d,hn,hd,dy,quiet⟩ := quiet_cell Z hw py enum onto bs stage part hx hy' dis
  obtain_dep ⟨v,hv,vy,vd⟩ := pr.2.2.2 _ _ yy _ hd dy
  refine ⟨n,v,hn,hv,vy,?_⟩
  intro m hm nm a ha U p u j t cyl maj pu uj jt r hr rv ru rt
  obtain_dep ⟨s,hs,rs⟩ := pr.1.2.2 _ hr
  have ad := ((law _ _).mp rs).2
  exact quiet.2 _ hm nm _ ha _ _ _ _ cyl maj pu uj _ hs (pr.2.2.1 _ _ _ _ rs vd rv)
    ((ad.2.2 _ _ (track.2.2.1 _ _ pu)).mp ru) ((ad.2.2 _ _ jt).mp rt)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
