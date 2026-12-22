import Formalizations.UniversalNull.VotingName
import Formalizations.UniversalNull.TrackedBit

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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M e J e) (vote : VotingName Z e J w P μ H δ s h ord)
    (os : Cond_order_d M s R s)

def CoherentAt (M : Structure.{u}) (e J μ P s R : M.Domain) : Prop :=
  ∀ Γ, Generic_d M e J e Γ → ∀ x, M.mem x P →
    ∀ p q, M.mem p s → M.mem q s → Seen M μ x p Γ → Seen M μ x q Γ →
      ∃ r, M.mem r s ∧ ent r p R ∧ ent r q R

variable (coh : CoherentAt M e J μ P s R)
    (down : ∀ p q, M.mem p s → M.mem q s → ent p q R →
      ∀ n, M.mem n w → RowBit_d M H δ n q → RowBit_d M H δ n p)

include py ord vote os coh down in
theoremₛ vote_window (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b e) (hz : M.mem z e) (hn : M.mem n w)
    (pin : BitWindow_d M e J b h m a n v z)
    (hx : M.mem x P) (ag : Agree_d M m a x) (hp : M.mem p s)
    {z' : M.Domain} (hz' : M.mem z' e) (le : ent z' z J) (hit : AtLabel_d M μ x p z') :
    ∃ r, M.mem r s ∧ ent r p R ∧ (RowBit_d M H δ n r ↔ M.mem n v) := by
  obtain_dep ⟨Γ,g,g'⟩ := internal_generic_l ord enum onto hz' (proper Z hz')
  have gz := g.upward _ _ g' hz le
  have gb := g.upward _ _ gz hb pin.1
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf g gb
  obtain_dep ⟨Y,vy⟩ := name_value_l (R := J) (z := e) (U := Γ) vote.1
  have cd := bit_window_value Z ord g ι vy hb gz pin chk
  obtain_dep ⟨⟨Q,pq,ff⟩,_,_,rd⟩ := vote.2 Γ g b gb ι chk Y vy
  obtain_dep ⟨y,_,xy⟩ := ff.2.2 (ι x) ((pq _).mpr (by
    intro i ix
    obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp ix
    exact (image_member_l ι inj all).mpr ((py _).mp hx j hj)))
  have law := (rd _ hx _ xy n hn).symm.trans
    ((cd _ _ xy ((old_agree ι inj all).mpr ag)).trans (image_member_l ι inj all))
  by_cases yes : M.mem n v
  · obtain_dep ⟨q,hq,bit,see⟩ := law.mpr yes
    obtain_dep ⟨r,hr,rp,rq⟩ := coh Γ g _ hx p q hp hq ⟨_,g',hit⟩ see
    exact ⟨r,hr,rp,iff_of_true (down _ _ hr hq rq n hn bit) yes⟩
  exact ⟨p,hp,os.refl p hp,iff_of_false (fun pos =>
    yes (law.mp ⟨p,hp,pos,_,g',hit⟩)) yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
