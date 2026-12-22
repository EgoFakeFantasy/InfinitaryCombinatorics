import Formalizations.UniversalNull.CohenGrid
import Formalizations.UniversalNull.ActionGeneration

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
open Forest Insertion
variable (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ext : ∀ p q, ent p q J ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)
    (sw : Swap_d pairs w σ)

variable (M : Structure.{u}) in
set_predicate Moved_d / moved_m (σ p q) in M :=
  ⟪∀ j y, entry_sat_l(j,y,q) ↔ ∃ i, entry_sat_l(i,j,σ) ∧ entry_sat_l(i,y,p)⟫

include hw sw in
theoremₛ move_string (hp : Fn_d pairs w w Y p) :
    ∃ q, Fn_d pairs w w Y q ∧ Moved_d M σ p q := by
  obtainₛ P,pr := ⟪w × Y⟫ using pairs
  obtainₛ g,ff,read := ⟪t ∈ p ↦ u ∈ P | ∃ i j y, kpair_sat_l(t,i,y) ∧
    kpair_sat_l(u,j,y) ∧ entry_sat_l(i,j,σ)⟫ using pairs
  case total =>
    intro t ht
    obtain_dep ⟨i,y,ti⟩ := hp.1.1.1 t ht
    obtain_dep ⟨j,_,ij⟩ := sw.1.2.2 i (hp.1.2 i y ⟨t,ti,ht⟩).1
    obtain_dep ⟨u,uj⟩ := (pairs).total j y
    exact ⟨u,i,j,y,ti,uj,ij⟩
  case unique =>
    rintro t _ u v ⟨i,j,y,ti,uj,ij⟩ ⟨s,k,z,ts,vk,sk⟩
    obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M ti ts
    exact (pairs).unique uj (sw.1.1.2 i k j sk ij ▸ vk)
  case bound =>
    rintro t u ht ⟨i,j,y,ti,uj,ij⟩
    exact (pr u).mpr ⟨j,sw.1.output_mem_of_pairMember ij,y,(hp.1.2 i y ⟨t,ti,ht⟩).2,uj⟩
  obtainₛ q,ran := ⟪ranₛ(g)⟫
  have get u (hu : M.mem u q) : ∃ j y, KPair_d M u j y := by
    obtain_dep ⟨t,tu⟩ := (ran u).mp hu
    obtain_dep ⟨_,_,j,y,_,uj,_⟩ := (read t u).mp tu
    exact ⟨j,y,uj⟩
  have moved : Moved_d M σ p q := by
    intro j y
    constructor
    · rintro ⟨u,uj,hu⟩
      obtain_dep ⟨t,tu⟩ := (ran u).mp hu
      obtain_dep ⟨ht,i,j',y',ti,uj',ij⟩ := (read t u).mp tu
      obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M uj uj'
      exact ⟨i,ij,t,ti,ht⟩
    rintro ⟨i,ij,t,ti,ht⟩
    obtain_dep ⟨u,uj⟩ := (pairs).total j y
    exact ⟨u,uj,(ran u).mpr ⟨t,(read t u).mpr ⟨ht,i,j,y,ti,uj,ij⟩⟩⟩
  have fq : fn g p q := ⟨ff.1,ff.2.1,fun t ht => by
    obtain_dep ⟨u,_,tu⟩ := ff.2.2 t ht
    exact ⟨u,(ran u).mpr ⟨t,tu⟩,tu⟩⟩
  have sq := ZF.finite_image_l pairs zf hw hp.2 fq (by
    intro u hu
    obtain_dep ⟨t,tu⟩ := (ran u).mp hu
    exact ⟨t,ff.input_mem_of_pairMember tu,tu⟩)
  refine ⟨q,⟨⟨⟨get,?_⟩,?_⟩,sq⟩,moved⟩
  · intro j y z jy jz
    obtain_dep ⟨i,ij,iy⟩ := (moved j y).mp jy
    obtain_dep ⟨s,sj,sz⟩ := (moved j z).mp jz
    have eq := sw.1.1.2 j i s (sw.2.1 i j ij) (sw.2.1 s j sj)
    subst s
    exact hp.1.1.2 i y z iy sz
  intro j y jy
  obtain_dep ⟨i,ij,iy⟩ := (moved j y).mp jy
  exact ⟨sw.1.output_mem_of_pairMember ij,(hp.1.2 i y iy).2⟩

include sw in
theoremₛ moved_reverse (hp : Fn_d pairs w w Y p) (mv : Moved_d M σ p q) :
    Moved_d M σ q p := by
  intro i y
  constructor
  · intro iy
    obtain_dep ⟨j,_,ij⟩ := sw.1.2.2 i (hp.1.2 i y iy).1
    exact ⟨j,sw.2.1 i j ij,(mv j y).mpr ⟨i,ij,iy⟩⟩
  rintro ⟨j,ji,jy⟩
  obtain_dep ⟨s,sj,sy⟩ := (mv j y).mp jy
  exact sw.1.1.2 j s i (sw.2.1 s j sj) ji ▸ sy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
