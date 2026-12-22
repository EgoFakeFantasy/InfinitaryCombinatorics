import Formalizations.UniversalNull.StageRoom
import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.Rectangles

/-! A small set of representatives suffices for all inherited positive orders and all graphs between small carriers. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput Samples.Pricing
variable {Γ Δ Ω Θ Ξ Φ Ψ : M.Domain}
    (ia : M.IsInfiniteCardinal pairs w a) (sk : Ground.Level_d pairs a k)
    (ik : M.IsInfiniteCardinal pairs w k)
variable (room : Room_d pairs w P u a k Γ Ξ)

include hw ia room in
theoremₛ room_kpair (pab : KPair_d M p x y) (hx : M.mem x Ξ) (hy : M.mem y Ξ) : M.mem p Ξ := by
  have insert {q i j : M.Domain} (hi : M.mem i Ξ) (hj : M.mem j Ξ)
      (pr : ∀ v, M.mem v q ↔ v = i ∨ v = j) : M.mem q Ξ := by
    refine room.2.2.2.1 q ?_ (CantorMass.trans Z
      (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw pr)) ia.2)
    intro v hv
    rcases (pr _).mp hv with rfl | rfl
    · exact hi
    exact hj
  obtain_dep ⟨s,t,hs,ht,hp⟩ := pab
  exact insert (insert hx hx (fun v => (hs v).trans or_self_iff.symm)) (insert hx hy ht) hp

include hw ia room in
theoremₛ room_relation (left : M.MemberSubset A Ξ) (right : M.MemberSubset B Ξ)
    (al : card A a) (bl : card B a)
    (inside : ∀ p, M.mem p R → ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y) :
    M.mem R Ξ ∧ M.MemberSubset R Ξ ∧ card R a := by
  obtainₛ D,sq := ⟪A × B⟫ using pairs
  have size := CantorMass.trans Z (CantorMass.inc Z (fun p h => (sq p).mpr (inside p h)))
    (ZF.infinite_product_l pairs zf hw ia al bl sq)
  have sub : M.MemberSubset R Ξ := by
    intro p hp
    obtain_dep ⟨x,hx,y,hy,xy⟩ := inside _ hp
    exact room_kpair Z hw ia room xy (left _ hx) (right _ hy)
  exact ⟨room.2.2.2.1 _ sub size,sub,size⟩

include hw ia room in
theoremₛ room_carrier (part : PositiveCarrier_d pairs U L u E J c)
    (sub : M.MemberSubset U Ξ) (small : card U a) : M.mem E Ξ ∧ M.mem J Ξ ∧ M.mem c Ξ := by
  have eu : M.MemberSubset E U := fun _ h => ((part.1.1 _).mp h).1
  have ex : M.MemberSubset E Ξ := fun _ h => sub _ (eu _ h)
  have size := CantorMass.trans Z (CantorMass.inc Z eu) small
  refine ⟨room.2.2.2.1 _ ex size,(room_relation Z hw ia room ex ex size size ?_).1,
    ex _ part.2.2.1⟩
  intro p hp
  obtain_dep ⟨x,y,xy⟩ := part.2.1 _ hp
  have h := (part.1.2 _ _).mp ⟨p,xy,hp⟩
  exact ⟨x,h.1,y,h.2.1,xy⟩

include hw ia room in
theoremₛ room_function (left : M.MemberSubset A Ξ) (right : M.MemberSubset B Ξ)
    (al : card A a) (bl : card B a) (ff : fn f A B) : M.mem f Ξ := by
  refine (room_relation Z hw ia room left right al bl ?_).1
  intro p hp
  obtain_dep ⟨x,y,xy⟩ := ff.1.1 _ hp
  exact ⟨x,ff.input_mem_of_pairMember ⟨p,xy,hp⟩,y,ff.output_mem_of_pairMember ⟨p,xy,hp⟩,xy⟩

include room in
theoremₛ room_regular (inner : M.MemberSubset C Ξ) (count : card C a)
    (ro : Regular_d M C S B R z) : M.MemberSubset B Ξ := by
  intro x hx
  have sub : M.MemberSubset x C := fun _ h => (((ro.1 _).mp hx).1 _ h).1
  exact room.2.2.2.1 x (fun _ h => inner _ (sub _ h)) (CantorMass.trans Z (CantorMass.inc Z sub) count)

include hw ia room in
theoremₛ room_order (sub : M.MemberSubset B Ξ) (small : card B a)
    (ro : Regular_d M C S B R z) (graph : M.IsSetRelation pairs R) : M.mem R Ξ := by
  refine (room_relation Z hw ia room sub sub small small ?_).1
  intro p hp
  obtain_dep ⟨x,y,xy⟩ := graph _ hp
  have h := (ro.2.2 _ _).mp ⟨p,xy,hp⟩
  exact ⟨x,h.1,y,h.2.1,xy⟩

include hw ia room in
theoremₛ room_grid (left : M.MemberSubset C Ξ) (right : M.MemberSubset Q Ξ) (lc : card C a)
    (rc : card Q a) (grid : Grid_d M C S Q N f g X T) :
    M.MemberSubset X Ξ ∧ card X a := by
  refine (room_relation Z hw ia room left right lc rc (R := X) ?_).2
  intro p hp
  obtain_dep ⟨x,hx,y,hy,xy,_⟩ := (grid.1 _).mp hp
  exact ⟨x,hx,y,hy,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
