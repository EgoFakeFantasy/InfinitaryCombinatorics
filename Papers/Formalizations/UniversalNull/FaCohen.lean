import Formalizations.UniversalNull.FaRows
import Formalizations.UniversalNull.Ordinary
import YesMetaZFC.SetTheory.FunctionRetraction

/-! In the quotient of an ordinary product, conditions with the same second coordinate form a directed set. -/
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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include hw od oc pr hb top in
theoremₛ fa_countable_factor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (grid : Ordinary_d pairs D V F J C S) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (count : card F w) : Fa_d pairs w D V b C S f := by
  obtain_dep ⟨c,hc,_⟩ := pr.2.1 b hb
  obtain_dep ⟨x,hx,_⟩ := pg.1.2.2 c hc
  obtain_dep ⟨j,ij⟩ := count
  obtain_dep ⟨k,fk,ret⟩ := ZF.injection_retract_l pairs zf ij (fun _ h => h) hx
  obtainₛ B,un := ⟪w ∪ C⟫
  obtainₛ H,gr,row := ⟪n,p ∈ B | ∃ a ∈ F, entry_sat_l(n,a,k) ∧ entry_sat_l(p,a,g)⟫ using pairs
  have put {n p a} (hn : M.mem n w) (hp : M.mem p C) (ha : M.mem a F) (na : ent n a k)
      (pa : ent p a g) := (row n p).mpr ⟨(un _).mpr (.inl hn),(un _).mpr (.inr hp),a,ha,na,pa⟩
  have make {i a} (hi : M.mem i D) (ha : M.mem a F) :
      ∃ r, M.mem r C ∧ ent r i f ∧ ent r a g := by
    obtain_dep ⟨r,ra⟩ := (pairs).total i a
    have hr := (grid.1 r).mpr ⟨i,hi,a,ha,ra⟩
    exact ⟨r,hr,(co.1 _ _).mpr ⟨hr,a,ra⟩,(co.2 _ _).mpr ⟨hr,i,ra⟩⟩
  apply fa_by_rows Z hw od oc pr hb top enum onto (H := H)
  · intro p hp
    obtain_dep ⟨a,ha,pa⟩ := pg.1.2.2 p hp
    obtain_dep ⟨n,hn,an'⟩ := ij.1.2.2 a ha
    exact ⟨n,hn,put hn hp ha (ret _ _ an') pa⟩
  · intro Ω gs n hn
    obtain_dep ⟨a,ha,na⟩ := fk.2.2 n hn
    obtain_dep ⟨i,gi⟩ := gs.inhabited
    obtain_dep ⟨r,hr,ri,ra⟩ := make (gs.proper _ gi).1 ha
    exact ⟨r,hr,⟨i,ri,gi⟩,put hn hr ha na ra⟩
  rintro Ω gs n hn p hp ⟨i,pi,gi⟩ np q hq ⟨l,ql,gl⟩ nq
  obtain_dep ⟨_,_,a,ha,na,pa⟩ := (row _ _).mp np
  obtain_dep ⟨_,_,y,_,ny,qy⟩ := (row _ _).mp nq
  obtain rfl := fk.1.2 _ _ _ ny na
  obtain_dep ⟨t,gt,ti,tl⟩ := gs.directed _ _ gi gl
  obtain_dep ⟨r,hr,rt,ry⟩ := make (gs.proper _ gt).1 ha
  have yy := pg.2.2.1 _ _ _ _ ry ry (oc.refl _ hr)
  have key := pair_of_coords co rt ry
  exact ⟨r,hr,⟨t,rt,gt⟩,put hn hr ha na ry,
    (grid.2 _ _).mpr ⟨hr,hp,(coord key (pair_of_coords co pi pa)).mpr ⟨ti,yy⟩⟩,
    (grid.2 _ _).mpr ⟨hr,hq,(coord key (pair_of_coords co ql qy)).mpr ⟨tl,yy⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
