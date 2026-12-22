import Formalizations.UniversalNull.TapeChoice
import Formalizations.UniversalNull.PackedColumns
import Formalizations.UniversalNull.OtherTracks

/-! The isomorphism intertwines the original labels on base columns and the chart on each specified random coordinate. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}

section
variable (M : Structure.{u})
set_predicate ReadsTape_d / readsTape_m (w P h Ψ r U x) in M :=
  ⟪∃ W v, bitPull_sat_l(w,P,h,U,W) ∧ entry_sat_l(W,v,Ψ) ∧ entry_sat_l(v,x,r)⟫

set_predicate MovesBase_d / movesBase_m (Γ Φ r Γ₁) in M :=
  ⟪∀ σ γ τ, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,τ,Γ₁) →
    ∀ p q a b x y, entry_sat_l(p,q,γ) → entry_sat_l(p,a,Φ) → entry_sat_l(q,b,Φ) →
      entry_sat_l(a,x,r) → entry_sat_l(b,y,r) → entry_sat_l(x,y,τ)⟫

set_predicate KeyEvent_d / keyEvent_m (P i σ U W) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ P ∧ ∃ y ∈ W, Prefix.point_sat_l(σ,i,x,i,y)⟫
end

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TapeMoves_d / tapeMoves_m (w P E J Ψ r Γ₁) in M using Λ :=
  ⟪∀ σ τ, entry_sat_l(σ,τ,Γ₁) → ∀ i ∈ E, ∀ h, channel_sat_l(w,J,w,i,h) →
    ∀ U W x y, CantorMass.clopen_sat_l(w,P,U) → CantorMass.clopen_sat_l(w,P,W) →
      keyEvent_sat_l(P,i,σ,U,W) → readsTape_sat_l(w,P,h,Ψ,r,U,x) →
      readsTape_sat_l(w,P,h,Ψ,r,W,y) → entry_sat_l(x,y,τ)⟫

include hw py onto base input in
theoremₛ key_event (st : ent σ τ Γ₁)
    (pre : KeyEvent_d M P i σ T W) (tx : ent T x Ψ) (wy : ent W y Ψ) : ent x y τ := by
  have tmp := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,up,_⟩ := tmp
  obtain_dep ⟨γ,_,sg⟩ := base.2.2.1.1.2.2 _ (up.1.input_mem_of_pairMember st)
  obtain_dep ⟨a,h,sa,_,chart,_,_,_,move⟩ := key_movement Z hw py enum onto base input sg
  have eq := up.1.1.2 _ _ _ sa st
  subst a
  refine move _ _ _ _ ?_ tx wy
  intro p
  exact (pre p).trans (and_congr Iff.rfl (exists_congr fun q =>
    and_congr Iff.rfl (chart _ _).symm))

include hw py onto base input in
theoremₛ initial_motion (unit : ∀ x y, ent x y r ↔ M.mem x D ∧ y = x) :
    MovesBase_d M Γ Φ r Γ₁ := by
  have tmp := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,up,_⟩ := tmp
  intro σ γ τ sg st p q a b x y pq pa qb ax by'
  obtain rfl := ((unit _ _).mp ax).2
  obtain rfl := ((unit _ _).mp by').2
  obtain_dep ⟨v,_,sv,_,_,_,move,_⟩ := key_movement Z hw py enum onto base input sg
  exact up.1.1.2 _ _ _ sv st ▸ move _ _ _ _ pq pa qb

include Z py in
theoremₛ read_single_tape (ch : Channel_d pairs w J w i h)
    (id : ∀ n, M.mem n w → Bit_d M J i n w n)
    (unit : ∀ x y, ent x y r ↔ M.mem x D ∧ y = x)
    (cu : Clopen_d M w P T) (read : ReadsTape_d M w P h Ψ r T x) : ent T x Ψ := by
  obtain_dep ⟨W,v,pull,wv,vx⟩ := read
  have eq : W = T := by
    apply Z.1.eq_of_same_members
    intro p
    rw [pull]
    have self (hp : M.mem p P) : BitRead_d M w h p p := by
      refine ⟨(py _).mp hp,?_⟩
      intro n j nj
      have hn := ch.1.1.input_mem_of_pairMember nj
      rw [ch.1.1.1.2 _ _ _ nj ((ch.2 _ _).mpr ⟨hn,id n hn⟩)]
    exact ⟨fun ⟨hp,q,hq,pq⟩ => bit_unique Z ch.1.1 pq (self hp) ▸ hq,
      fun hp => ⟨cu.1 _ hp,p,hp,self (cu.1 _ hp)⟩⟩
  subst W
  exact ((unit _ _).mp vx).2.symm ▸ wv

include hw py onto base input in
theoremₛ first_tapes (single : ∀ c, M.mem c E ↔ c = i)
    (tapes : KeyTapes_d M w E J') (unit : ∀ x y, ent x y r ↔ M.mem x D ∧ y = x) :
    TapeMoves_d pairs w P E J' Ψ r Γ₁ := by
  intro σ τ st c hc h ch A B x y ca cb pre ax by'
  obtain rfl := (single _).mp hc
  have id := tapes.2 _ hc (fun _ h => (single _).mp h)
  exact key_event Z hw py enum onto base input st pre
    (read_single_tape Z py ch id unit ca ax) (read_single_tape Z py ch id unit cb by')

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
