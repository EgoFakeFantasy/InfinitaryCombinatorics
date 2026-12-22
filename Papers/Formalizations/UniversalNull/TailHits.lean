import Formalizations.UniversalNull.QuietMove
import Formalizations.UniversalNull.PrefixCylinderMoves

/-! Read a compression test on the actual Boolean columns and clopen events. -/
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
variable {α₁ δ : M.Domain}
variable {α₂ β₂ ψ γ₀ D₂ V₂ H₂ : M.Domain}
    (grid : Bits_d M w L O o e) (small : fin L)
    (hN : M.mem N w) (lay : Layout_d M P a₀ N L)
    (random : Full_d pairs w P D₂ V₂) (lk : ClopenLink_d pairs w P D₂ Ψ H₂)
open Compression
variable {π ξ₁ F₁ G₁ L₁ : M.Domain}
    (sec : ProjectSection_d pairs I J B R π Φ)
    (spec : Tests_d pairs w P D₂ L O o e δ a F₁ ψ H₂ G₁ D L₁)
variable {Γ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TailHits_d / tailHits_m (w P D V Φ Ψ I L O o e Γ q x) in M using Λ :=
  ⟪∀ n ∈ w, ∀ d ∈ I, entry_sat_l(d,x,V) →
    ∃ r ∈ I, entry_sat_l(r,d,V) ∧ ∃ m ∈ w, n ⊆ m ∧ ∃ Q σ γ q' y U v,
      Formula.satisfies_isFunctionFromTo_iff(Q,L,P) ∧
      Prefix.sends_sat_l(w,P,L,Q,m,σ) ∧ entry_sat_l(σ,γ,Γ) ∧ entry_sat_l(q,q',γ) ∧
      entry_sat_l(q',y,Φ) ∧ entry_sat_l(r,y,V) ∧
      Prefix.event_sat_l(P,L,O,o,e,m,Q,U) ∧ entry_sat_l(U,v,Ψ) ∧ entry_sat_l(r,v,V)⟫

include hw py part grid small hN lay random lk spec in
theoremₛ tail_run_on (alg : Cba_d pairs D V z) (map : ClopenMap_d pairs w P K z D V F Ψ)
    (run : Runs_d M D V G₁ L₁ i x) (hx : M.mem x D)
    (move : ∀ σ, M.mem σ F₁ → ∀ g, ent σ g ψ → ∀ y, ent i y g →
      ∀ m Q, M.MemberSubset a m → Pattern_d pairs P L δ a m Q → Sends_d pairs w P L Q m σ →
      ∃ γ q', ent σ γ Γ ∧ ent q q' γ ∧ ent q' y Φ) :
    TailHits_d pairs w P D V Φ Ψ I L O o e Γ q x := by
  intro n hn d hd dx
  obtain_dep ⟨R',test,read⟩ := test_at_level Z spec hn
  obtain_dep ⟨g,y,v,r,_,_,_,iy,gv,hr,rd,ry,rv⟩ := run_choice Z alg part run hx hd dx test
  obtain_dep ⟨_,_,m,hm,nm,am,Q,pat,⟨σ,hσ,sg,send⟩,U,⟨Y,ev,rep⟩,uv⟩ := (read _ _).mp gv
  obtain_dep ⟨γ,q',sg',qq,qy⟩ := move _ hσ _ sg _ iy _ _ am pat send
  have val := (read_link Z hw py random map lk (event_clopen Z hw small grid hN lay hm ev) rep).mp uv
  exact ⟨r,hr,rd,m,hm,nm,Q,σ,γ,q',y,Y,v,pat.1.1,send,sg',qq,qy,ry,ev,val,rv⟩

include hw py part grid small hN lay random lk spec in
theoremₛ tail_run (alg : Cba_d pairs D V z) (map : ClopenMap_d pairs w P K z D V F Ψ)
    (run : Runs_d M D V G₁ L₁ i x) (hx : M.mem x D)
    (move : ∀ σ, M.mem σ F₁ → ∀ g, ent σ g ψ → ∀ y, ent i y g →
      ∃ γ q', ent σ γ Γ ∧ ent q q' γ ∧ ent q' y Φ) :
    TailHits_d pairs w P D V Φ Ψ I L O o e Γ q x :=
  tail_run_on Z hw py part grid small hN lay random lk spec alg map run hx
    (fun σ hσ g sg y iy _ _ _ _ _ => move σ hσ g sg y iy)

include hw py onto stage part grid small hN lay sec in
theoremₛ miss_event (quiet : GridBound_d pairs w P B R b X D V z Φ Ψ I L O e n d)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (fq : fn Q L P)
    (ev : Prefix.Event_d M P L O o e m Q U) (uv : ent U v Ψ)
    (hd : M.mem d I) (hr : M.mem r I) (rd : ent r d V) (rv : ent r v V) (rp : ent r p π) :
    Misses_d M w P B R b X L Q m p := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,_⟩ := st
  obtain_dep ⟨D',V',A',S',z',rand,reg,_,_⟩ := randomBoxes_in_model Z w P hw py
  obtain_dep ⟨H',link⟩ := clopen_link Z hw py rand reg map
  obtainₛ W',rep := ⟪x ∈ D' | CantorMass.almost_sat_l(w,P,x,U)⟫ using pairs
  exact quiet_move Z hw py enum onto stage part grid small hN lay rand link sec quiet hm nm fq
    (U := W') ⟨U,ev,rep⟩ ((link _ _).mpr ⟨U,uv,rep⟩) hd (map.2 _ _ uv).2.1 hr rd rv rp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
