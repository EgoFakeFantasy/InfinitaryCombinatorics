import Formalizations.UniversalNull.CellNormal

/-! Coupling just column and clopen decisions suffices to interpret all ground events. -/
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
open Insertion
open Birth
variable {Φ Ψ Λ Θ Γ Δ Φ₀ Ψ₀ : M.Domain}
    (alg : BooleanZF.Cba_d pairs A R o) (pos : PositivePart_d M A R o C S)
    (big : BooleanZF.Cba_d pairs D V z) (part : PositivePart_d M D V z E T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {α₀ β₀ : M.Domain → Prop} (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
    (cols : ∀ p a, ent p a Φ → M.mem a A) (cells : ∀ U a, ent U a Ψ → M.mem a A)
    (cols' : ∀ p a, ent p a Φ₀ → M.mem a D) (cells' : ∀ U a, ent U a Ψ₀ → M.mem a D)
    (cp : ∀ p a, ent p a Φ → ∃ b, M.mem b D ∧ ent p b Φ₀)
    (cc : ∀ U a, ent U a Ψ → ∃ b, M.mem b D ∧ ent U b Ψ₀)

def Coupled (M : Structure.{u}) (Φ Ψ Φ₀ Ψ₀ : M.Domain) (α₀ β₀ : M.Domain → Prop) :=
  (∀ p x y, Entry_d M p x Φ → Entry_d M p y Φ₀ → (α₀ x ↔ β₀ y)) ∧
  (∀ U x y, Entry_d M U x Ψ → Entry_d M U y Ψ₀ → (α₀ x ↔ β₀ y))

variable (sync : Coupled M Φ Ψ Φ₀ Ψ₀ α₀ β₀)
include alg pos big part ga gb cols cells cols' cells' sync in
theoremₛ piece_sync (pU : CellPiece_d pairs A R Φ Ψ p U x)
    (pU' : CellPiece_d pairs D V Φ₀ Ψ₀ p U y) : α₀ x ↔ β₀ y := by
  obtain_dep ⟨a,b,pa,ub,m⟩ := pU
  obtain_dep ⟨a',b',pa',ub',n⟩ := pU'
  rw [hit_meet Z alg pos ga (cols _ _ pa) (cells _ _ ub) m,
    hit_meet Z big part gb (cols' _ _ pa') (cells' _ _ ub') n]
  exact and_congr (sync.1 _ _ _ pa pa') (sync.2 _ _ _ ub ub')

include alg pos big part ga gb cols cells cols' cells' cp cc sync in
theoremₛ normal_sync (matchCells : MatchingCells_d pairs A R o Φ Ψ D V z Φ₀ Ψ₀ x y) :
    α₀ x ↔ β₀ y := by
  obtain_dep ⟨U,I,J,nx,cut,ny⟩ := matchCells
  obtain_dep ⟨a,ua,read⟩ := normal_read Z alg pos ga cells nx
  obtain_dep ⟨b,ub,read'⟩ := normal_read Z big part gb cells' ny
  refine read.trans (Iff.trans (and_congr (sync.2 _ _ _ ua ub) (not_congr ?_)) read'.symm)
  constructor
  · rintro ⟨i,hi,gi⟩
    obtain_dep ⟨p,L,c,d,pc,ld,m⟩ := nx.1 _ hi
    obtain_dep ⟨c',hc,pc'⟩ := cp _ _ pc
    obtain_dep ⟨d',hd,ld'⟩ := cc _ _ ld
    obtain_dep ⟨j,mj⟩ := big.meet _ _ hc hd
    have old : CellPiece_d pairs A R Φ Ψ p L i := ⟨c,d,pc,ld,m⟩
    have fresh : CellPiece_d pairs D V Φ₀ Ψ₀ p L j := ⟨c',d',pc',ld',mj⟩
    exact ⟨j,(cut _).mpr ⟨mj.1,i,hi,p,L,old,fresh⟩,
      (piece_sync Z alg pos big part ga gb cols cells cols' cells' sync old fresh).mp gi⟩
  rintro ⟨j,hj,gj⟩
  obtain_dep ⟨_,i,hi,_,_,old,fresh⟩ := (cut _).mp hj
  exact ⟨i,hi,(piece_sync Z alg pos big part ga gb cols cells cols' cells' sync old fresh).mpr gj⟩

include alg pos big part onto cols cells cols' cells' cp cc in
theoremₛ normal_hom (dense : DenseNormals_d pairs A R o Φ Ψ)
    (lift : ∀ β₀, Generic_d M E T E β₀ → ∃ α₀, Generic_d M C S C α₀ ∧ Coupled M Φ Ψ Φ₀ Ψ₀ α₀ β₀) :
    ∃ h, BooleanZF.Cbh_d pairs A R o D V z h ∧
      ∀ α₀ β₀, Generic_d M C S C α₀ → Generic_d M E T E β₀ → Coupled M Φ Ψ Φ₀ Ψ₀ α₀ β₀ →
        ∀ x y, ent x y h → (α₀ x ↔ β₀ y) := by
  obtainₛ B,un := ⟪A ∪ D⟫
  obtainₛ Q,rel,read := ⟪i,j ∈ B | matchingCells_sat_l(A,R,o,Φ,Ψ,D,V,z,Φ₀,Ψ₀,i,j)⟫ using pairs
  have dom x (hx : M.mem x A) (nz : x ≠ o) : ∃ i j, M.mem i A ∧ i ≠ o ∧ ent i x R ∧
      M.mem j D ∧ ent i j Q := by
    obtain_dep ⟨i,U,I,ni,nz',ix⟩ := dense _ hx nz
    obtain_dep ⟨j,hj,ij⟩ := copy_normal Z big ni cc Φ₀
    have hi := normal_mem Z ni
    exact ⟨i,j,hi,nz',ix,hj,(read _ _).mpr ⟨(un _).mpr (.inl hi),(un _).mpr (.inr hj),ij⟩⟩
  have pairsRead α₀ β₀ (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
      (couple : Coupled M Φ Ψ Φ₀ Ψ₀ α₀ β₀) i j (_ : M.mem i A) (_ : M.mem j D) (ij : ent i j Q) :=
    normal_sync Z alg pos big part ga gb cols cells cols' cells' cp cc couple ((read _ _).mp ij).2.2
  obtain_dep ⟨h,hom,hit⟩ := transfer_from_dense Z alg pos big part enum onto dom (by
    intro β₀ gb
    obtain ⟨α₀,ga,s⟩ := lift β₀ gb
    exact ⟨α₀,ga,pairsRead _ _ ga gb s⟩)
  exact ⟨h,hom,fun α₀ β₀ ga gb s => hit _ _ ga gb (pairsRead _ _ ga gb s)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
