import Formalizations.UniversalNull.TubeMotion
import Formalizations.UniversalNull.MoveSide
import Formalizations.UniversalNull.QuietMove
import Formalizations.UniversalNull.SourceMajority

/-! Pull a negative majority decision back under the actual two-step action. -/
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

variable {π ψ ρ₁ γ σ₁ ι χ : M.Domain}

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate OnKey_d / onKey_m (P i σ h) in M :=
  ⟪∀ u ∈ P, ∀ v ∈ P, Prefix.point_sat_l(σ,i,u,i,v) → entry_sat_l(u,v,h)⟫

set_predicate KeyInvariant_d / keyInvariant_m (w P B R b A T C X i σ ρ) in M using Λ :=
  ⟪aut_sat_l(B,R,B,ρ) ∧ entry_sat_l(b,b,ρ) ∧
    ∃ h l u H, admissible_sat_l(w,P,h,l) ∧ OnKey_d(P,i,σ,h) ∧
      check_sat_l(b,h,u) ∧ namedSpatial_sat_l(B,R,A,T,u,H) ∧
      ∀ x y, matchStep_sat_l(B,R,C,ρ,H,x,y) → (x ∈ X ↔ y ∈ X)⟫
end

include hw py enum onto stage in
theoremₛ transfer_miss (hx : M.mem X D) (inv : KeyInvariant_d pairs w P B R b A T C X i σ ρ)
    (send : Sends_d pairs w P L Q n σ) (fq : fn Q L P) (hn : M.mem n w)
    (miss : Misses_d M w P B R b X L Q n p) (pq : ent p q ρ)
    (hm : M.mem m w) (hc : M.mem u L) (ct : Tile_d M u i m a) (cyl : Tube_d M P m a I) :
    ¬ HasMajority_d M B R b w X I q := by
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  obtain_dep ⟨aut,fix,h,l,u',H',adm,key,cf,named,invar⟩ := inv
  obtain_dep ⟨y,_,uy⟩ := fq.2.2 _ hc
  obtain_dep ⟨J,cj⟩ := tube Z P n y
  obtain ⟨pre,forth,back⟩ := move_tubes Z hw py hm hn cyl cj adm.1
    (fun x xp v vp r => key x xp v vp (send.1 _ hc _ _ _ _ ct uy _ xp _ vp r))
  obtain ⟨hp,hq⟩ := aut.domain _ _ pq
  have out := KP.mem_irrefl_d kp w
  have absent := absent_side ord hp out (miss _ hc _ _ uy cj)
  have down := side_moves Z enum onto hw py ord top names pool step reg aut fix adm cf named
    (clopen_tube hn cj) pre forth back hx invar pq absent
  exact fun maj => out ((down q hq (ord.refl q hq)).mpr maj)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
