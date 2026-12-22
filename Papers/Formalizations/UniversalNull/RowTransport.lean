import Formalizations.UniversalNull.TileExchange
import Formalizations.UniversalNull.BoxSide

/-! Simultaneously match every designated cell. Every other point of
the old support is sent outside that support, with its payload intact. -/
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
variable {σ Q' : M.Domain} (hw : M.IsOmega w) (py : pow P w)
    (left : CellRow_d pairs w P E Q) (right : CellRow_d pairs w P E Q')
    (hN : M.mem N w)
    (src : TileRow_d pairs w P E Q N f) (dst : TileRow_d pairs w P E Q' N g)
    (sw : Swap_d pairs w σ)
    (away : ∀ k, M.mem k N → ∀ j, ent k j σ → ¬ M.mem j N)
variable (space : prod X w P) (fam : Family_d pairs w P X F)
include hw py left right hN src dst space fam

theoremₛ row_transport :
    ∃ h, M.mem h F ∧
      (∀ c u v k n a l m b, ent c u f → ent c v g → Tile_d M u k n a →
        Tile_d M v l m b → Carries_d pairs w P h k n a l m b) ∧
      ∀ k x, M.mem k N → M.mem x P → (∀ c u, ent c u f → ¬ Covers_d M u k x) →
        ∃ j, M.mem j w ∧ ¬ M.mem j N ∧ Point_d M h k x j x := by
  obtain_dep ⟨σ,sw,away⟩ := fresh_swap Z hw hN
  obtain_dep ⟨n,r,hn,rp,graph⟩ := whole_keys Z hw py space sw
  obtain_dep ⟨s,hs,move,rest⟩ := exchange_rows Z hw py left right hN src dst sw away space fam
  obtain_dep ⟨m,hm,sp⟩ := (fam s).mp hs
  obtain_dep ⟨d,hd,h,hp,comp⟩ := compose_pieces Z hw py space hn hm rp sp
  have fresh k x (hk : M.mem k N) (hx : M.mem x P) :
      ∃ j, M.mem j w ∧ ent k j σ ∧ Point_d M r k x j x := by
    obtain_dep ⟨j,hj,y,_,key⟩ := point_at Z space rp ((hw.isOrdinal kp).transitive N hN k hk) hx
    obtain ⟨kj,rfl⟩ := graph k x j y key
    exact ⟨j,hj,kj,key⟩
  refine ⟨h,(fam h).mpr ⟨d,hd,hp⟩,?_,?_⟩
  · intro c u v k i a l e b cu cv tu tv x hx y hy rep
    obtain_dep ⟨_,_,k',hk,_,_,_,_,tu',_⟩ := src.2 c u cu
    obtain ⟨rfl,_,_⟩ := tile_unique tu tu'
    obtain_dep ⟨j,_,kj,xj⟩ := fresh k x hk hx
    exact (comp k x l y).mpr ⟨j,x,xj,move c u v k j i a l e b cu cv tu kj tv x hx y hy rep⟩
  intro k x hk hx out
  obtain_dep ⟨j,hj,kj,xj⟩ := fresh k x hk hx
  exact ⟨j,hj,away k hk j kj,(comp k x j x).mpr ⟨j,x,xj,rest k j x hk kj hx out⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
